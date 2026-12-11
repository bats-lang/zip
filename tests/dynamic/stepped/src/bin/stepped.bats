#include "share/atspre_staload.hats"
#use array as A
#use file as F
#use result as R
#use sha256 as H
#use str as S
#use zip as Z

(* The resumable inflate (zip#101, keyword: inflate-step). data/NN.deflate is a stream of several blocks made by zlib
   (generate.py): stored, fixed, dynamic, and the three in one stream; data/NN.expect is "<kind> <sha256> <size>", zlib's
   inflation of it. Each stream is stepped to its end with inflate_step, one block a call (the 1 MiB form) and two blocks a
   call (the arena form), and each answer is compared with the synchronous inflate_cells_proved of the same stream, whose
   output is compared with zlib's. A state is also given up before its end (inflating_free); valgrind finds no leak. *)

#define DATA_COUNT 4

fn fail (name: string, index: int, what: string): bool = let
  val () = println! ("FAIL ", name, " ", index, ": ", what)
in false end

(* ---- the paths, as frozen arrays ---- *)

datavtype held(int) =
  | {l:agz}{n:pos | n < 1048576} held_mk(n) of ($A.frozen(byte, l, n, 1), $A.borrow(byte, l, n), int n)

fn held_new {l:agz}{n:pos | n < 1048576} (a: $A.arr(byte, l, n), n: int n): held(n) = let
  val @(fz, b) = $A.freeze<byte>(a)
in held_mk(fz, b, n) end

fn held_free {n:pos} (h: held(n)): void = let
  val ~held_mk(fz, b, _) = h
  val () = $A.drop<byte>(fz, b)
in $A.free<byte>($A.thaw<byte>(fz)) end

fn digit (n: int): char = int2char0(48 + n)

fn data_stream_path (i: int): held(15) = let
  var p = @[char][15]('d', 'a', 't', 'a', '/', digit(i / 10), digit(i mod 10), '.', 'd', 'e', 'f', 'l', 'a', 't', 'e')
in held_new($S.from_char_array(p, 15), 15) end

fn data_expect_path (i: int): held(14) = let
  var p = @[char][14]('d', 'a', 't', 'a', '/', digit(i / 10), digit(i mod 10), '.', 'e', 'x', 'p', 'e', 'c', 't')
in held_new($S.from_char_array(p, 14), 14) end

(* the size of the file, or minus one *)
fn held_size {n:pos} (h: !held(n)): [s:int] int s =
  case+ h of
  | @held_mk(fz, b, n) => let
      val r = (case+ $F.file_size(b, n) of ~$R.ok(s) => s | ~$R.err(_) => ~1)
    in fold@(h); r end

fn held_open {n:pos} (h: !held(n)): $R.result($F.fd, $F.io_error) =
  case+ h of
  | @held_mk(fz, b, n) => let
      val r = $F.file_open(b, n, $F.ReadOnly(), $F.OpenExisting(), 0)
    in fold@(h); r end

(* ---- a file in memory ---- *)

fun copy_bytes {ls:agz}{ns:pos}{ld:agz}{nd:pos}{j,m,at:nat | j <= m; m <= ns; at + m <= nd} .<m - j>.
  (src: !$A.arr(byte, ls, ns), dst: !$A.arr(byte, ld, nd), j: int j, m: int m, at: int at): void =
  if j >= m then ()
  else let
    val () = $A.set<byte>(dst, at + j, $A.get<byte>(src, j))
  in copy_bytes(src, dst, j + 1, m, at) end

fun load_chunks {ld:agz}{nd:pos}{lc:agz}{i:nat | i <= nd} .<nd - i>.
  (f: !$F.fd, dst: !$A.arr(byte, ld, nd), chunk: !$A.arr(byte, lc, 8192), nd: int nd, i: int i): bool =
  if i >= nd then true
  else (case+ $F.file_read(f, chunk, 8192) of
    | ~$R.err(_) => false
    | ~$R.ok(k) =>
      if k <= 0 then false
      else if i + k > nd then let
        val () = copy_bytes(chunk, dst, 0, nd - i, i)
      in load_chunks(f, dst, chunk, nd, nd) end
      else let
        val () = copy_bytes(chunk, dst, 0, k, i)
      in load_chunks(f, dst, chunk, nd, i + k) end)

datavtype blob =
  | blob_none
  | {l:agz}{n:pos | n <= 1048576} blob_some of ($A.arr(byte, l, n), int n)

fn blob_free (b: blob): void =
  case+ b of
  | ~blob_none() => ()
  | ~blob_some(a, _) => $A.free<byte>(a)

(* the whole file, at most a mebibyte; none when it is empty, longer or unreadable *)
fn load_file {n:pos} (h: !held(n)): blob = let
  val size = held_size(h)
in
  if size <= 0 then blob_none()
  else if size > 1048576 then blob_none()
  else (case+ held_open(h) of
    | ~$R.err(_) => blob_none()
    | ~$R.ok(f) => let
        val dst = $A.alloc<byte>(size)
        val chunk = $A.alloc<byte>(8192)
        val ok = load_chunks(f, dst, chunk, size, 0)
        val () = $A.free<byte>(chunk)
        val () = $R.discard<int><$F.io_error>($F.file_close(f))
      in
        if ok then blob_some(dst, size) else (let val () = $A.free<byte>(dst) in blob_none() end)
      end)
end

(* ---- the expectation ---- *)

fun digits_value {l:agz}{n:pos}{i:nat | i <= n} .<n - i>. (a: !$A.arr(byte, l, n), n: int n, i: int i, acc: int): int =
  if i >= n then acc
  else let
    val d = byte2int0($A.get<byte>(a, i)) - 48
  in
    if d < 0 then acc else if d > 9 then acc else if acc > 100000000 then acc else digits_value(a, n, i + 1, acc * 10 + d)
  end

fun hex_equal {l1:agz}{n1:pos}{l2:agz}{at,i:nat | i <= 64} .<64 - i>.
  (a: !$A.arr(byte, l1, n1), n1: int n1, at: int at, b: !$A.arr(byte, l2, 64), i: int i): bool =
  if i >= 64 then true
  else if at + i < n1 then (if byte2int0($A.get<byte>(a, at + i)) = byte2int0($A.get<byte>(b, i)) then hex_equal(a, n1, at, b, i + 1) else false)
  else false

(* whether the output of size size and hash digest (64 hex digits) is what the expectation file e says, as its n bytes *)
fn matches {le:agz}{ne:pos}{ld:agz} (e: !$A.arr(byte, le, ne), ne: int ne, digest: !$A.arr(byte, ld, 64), size: int): bool =
  if ne < 68 then false
  else hex_equal(e, ne, 2, digest, 0) && digits_value(e, ne, 67, 0) = size

(* ---- stepped to the end, against the synchronous form ---- *)

(* the 1 MiB form stepped to its answer, blocks a call, at most fuel calls (a stream has fewer blocks than bits); the answer
   and the number of calls of inflate_step. A state left when the fuel is spent is given up, and the answer is too_large,
   which no stream of the test is *)
fun step_cells {c:$A.cells}{blocks:pos}{fuel:nat} .<fuel>.
  (stepped: $Z.inflate_stepped(c, false), blocks: int blocks, calls: int, fuel: int fuel): @($Z.inflated_cells(c), int) =
  case+ stepped of
  | ~$Z.inflate_more(state) =>
    if fuel > 0 then step_cells($Z.inflate_step(state, blocks), blocks, calls + 1, fuel - 1)
    else ($Z.inflating_free(state); @($Z.inflated_cells_too_large(), calls))
  | ~$Z.inflate_cells_finished(answer) => @(answer, calls)

(* the arena form stepped to its answer, blocks a call; a state left when the fuel is spent is given up, as no_memory *)
fun step_arena {c:$A.cells}{blocks:pos}{fuel:nat} .<fuel>.
  (stepped: $Z.inflate_stepped(c, true), blocks: int blocks, calls: int, fuel: int fuel): @($Z.inflated_cells_arena(c), int) =
  case+ stepped of
  | ~$Z.inflate_more(state) =>
    if fuel > 0 then step_arena($Z.inflate_step(state, blocks), blocks, calls + 1, fuel - 1)
    else ($Z.inflating_free(state); @($Z.inflated_arena_no_memory(), calls))
  | ~$Z.inflate_arena_finished(answer) => @(answer, calls)

fun barr_same {l1,l2:agz}{n:nat}{c1,c2:$A.cells}{i:nat | i <= n} .<n - i>.
  (a: !$A.barr(l1, n, c1), b: !$A.barr(l2, n, c2), n: int n, i: int i): bool =
  if i >= n then true
  else let
    val (_ | x) = $A.barr_get(a, i)
    val (_ | y) = $A.barr_get(b, i)
  in if x = y then barr_same(a, b, n, i + 1) else false end

(* the cells of the arena form's output against those of the 1 MiB form's *)
fun arena_same {output,junk,buffer:$A.cells}{la:agz}{max,size:nat | size <= max}{l:agz}{n:nat}{c:$A.cells}{i:nat | i <= size} .<size - i>.
  (output_len: $A.CLEN(output, size), appended: $A.APPEND(output, junk, buffer) | buffer: !$A.barr(la, max, buffer), size: int size, b: !$A.barr(l, n, c), n: int n, i: int i): bool =
  if i >= size then true
  else if i >= n then false
  else let
    val (_ | x) = $Z.inflated_arena_get(output_len, appended | buffer, i)
    val (_ | y) = $A.barr_get(b, i)
  in if x = y then arena_same(output_len, appended | buffer, size, b, n, i + 1) else false end

fn cells_drop {c:$A.cells} (answer: $Z.inflated_cells(c)): void =
  case+ answer of
  | ~$Z.inflated_cells_done(_, _ | a, _) => $A.barr_free(a)
  | ~$Z.inflated_cells_empty(_ | ) => ()
  | ~$Z.inflated_cells_malformed() => ()
  | ~$Z.inflated_cells_too_large() => ()

fn arena_drop {c:$A.cells} (answer: $Z.inflated_cells_arena(c)): void =
  case+ answer of
  | ~$Z.inflated_arena_done(_, _, _, lent | arena, output, _) => $Z.inflated_arena_release(lent | arena, output)
  | ~$Z.inflated_arena_empty(_ | ) => ()
  | ~$Z.inflated_arena_malformed() => ()
  | ~$Z.inflated_arena_too_large() => ()
  | ~$Z.inflated_arena_no_memory() => ()

(* the stepped 1 MiB answer against the synchronous one: the same constructor, and for an output, the same cells *)
fn same_cells {c:$A.cells} (synchronous: $Z.inflated_cells(c), stepped: $Z.inflated_cells(c)): bool =
  case+ synchronous of
  | ~$Z.inflated_cells_done(_, _ | a, size) =>
    (case+ stepped of
     | ~$Z.inflated_cells_done(_, _ | b, size2) => let
         val ok = (if size = size2 then barr_same(a, b, size, 0) else false)
         val () = $A.barr_free(a)
         val () = $A.barr_free(b)
       in ok end
     | ~$Z.inflated_cells_empty(_ | ) => ($A.barr_free(a); false)
     | ~$Z.inflated_cells_malformed() => ($A.barr_free(a); false)
     | ~$Z.inflated_cells_too_large() => ($A.barr_free(a); false))
  | ~$Z.inflated_cells_empty(_ | ) =>
    (case+ stepped of
     | ~$Z.inflated_cells_done(_, _ | b, _) => ($A.barr_free(b); false)
     | ~$Z.inflated_cells_empty(_ | ) => true
     | ~$Z.inflated_cells_malformed() => false
     | ~$Z.inflated_cells_too_large() => false)
  | ~$Z.inflated_cells_malformed() =>
    (case+ stepped of
     | ~$Z.inflated_cells_done(_, _ | b, _) => ($A.barr_free(b); false)
     | ~$Z.inflated_cells_empty(_ | ) => false
     | ~$Z.inflated_cells_malformed() => true
     | ~$Z.inflated_cells_too_large() => false)
  | ~$Z.inflated_cells_too_large() =>
    (case+ stepped of
     | ~$Z.inflated_cells_done(_, _ | b, _) => ($A.barr_free(b); false)
     | ~$Z.inflated_cells_empty(_ | ) => false
     | ~$Z.inflated_cells_malformed() => false
     | ~$Z.inflated_cells_too_large() => true)

(* the stepped arena answer against the synchronous 1 MiB one, for an output that fits both: the same cells, or both empty or malformed *)
fn same_arena {c:$A.cells} (synchronous: $Z.inflated_cells(c), stepped: $Z.inflated_cells_arena(c)): bool =
  case+ stepped of
  | ~$Z.inflated_arena_done(_, output_len, appended, lent | arena, output, size) => let
      val ok = (case+ synchronous of
        | ~$Z.inflated_cells_done(_, _ | b, n) => let
            val same = (if size = n then arena_same(output_len, appended | output, size, b, n, 0) else false)
            val () = $A.barr_free(b)
          in same end
        | ~$Z.inflated_cells_empty(_ | ) => false
        | ~$Z.inflated_cells_malformed() => false
        | ~$Z.inflated_cells_too_large() => false)
      val () = $Z.inflated_arena_release(lent | arena, output)
    in ok end
  | ~$Z.inflated_arena_empty(_ | ) =>
    (case+ synchronous of
     | ~$Z.inflated_cells_done(_, _ | b, _) => ($A.barr_free(b); false)
     | ~$Z.inflated_cells_empty(_ | ) => true
     | ~$Z.inflated_cells_malformed() => false
     | ~$Z.inflated_cells_too_large() => false)
  | ~$Z.inflated_arena_malformed() =>
    (case+ synchronous of
     | ~$Z.inflated_cells_done(_, _ | b, _) => ($A.barr_free(b); false)
     | ~$Z.inflated_cells_empty(_ | ) => false
     | ~$Z.inflated_cells_malformed() => true
     | ~$Z.inflated_cells_too_large() => false)
  | ~$Z.inflated_arena_too_large() =>
    (case+ synchronous of
     | ~$Z.inflated_cells_done(_, _ | b, _) => ($A.barr_free(b); false)
     | ~$Z.inflated_cells_empty(_ | ) => false
     | ~$Z.inflated_cells_malformed() => false
     | ~$Z.inflated_cells_too_large() => false)
  | ~$Z.inflated_arena_no_memory() => (cells_drop(synchronous); false)

(* a state given up: the 1 MiB one before its first block, the arena one after one block *)
fn give_up {l:agz}{n:pos | n <= 1048576}{c:$A.cells} (size: $A.CLEN(c, n) | b: !$A.cborrow(l, n, c), n: int n): void = let
  val () = (case+ $Z.inflate_cells_start(size | b, n) of
    | ~$Z.inflate_more(state) => $Z.inflating_free(state)
    | ~$Z.inflate_cells_finished(answer) => cells_drop(answer))
in
  case+ $Z.inflate_cells_arena_start(size, $A.Arena64KiB() | b, n, 65536) of
  | ~$Z.inflate_more(state) =>
    (case+ $Z.inflate_step(state, 1) of
     | ~$Z.inflate_more(state2) => $Z.inflating_free(state2)
     | ~$Z.inflate_arena_finished(answer) => arena_drop(answer))
  | ~$Z.inflate_arena_finished(answer) => arena_drop(answer)
end

(* a stream stepped to its end, one block a call (the 1 MiB form) and two blocks a call (the arena form, 256 KiB: the outputs of
   the stepped streams fit it), each answer against
   the synchronous inflate_cells_proved of the same stream: the calls of the 1 MiB form, or minus one *)
fn step_stream {l:agz}{n:pos | n <= 1048576} (name: string, index: int, stream: $A.arr(byte, l, n), n: int n): int = let
  val (size_pf | barr) = $A.barr_of_arr(stream)
  val @(fz, b) = $A.barr_freeze(barr)
  val @(cells_answer, calls) = step_cells($Z.inflate_cells_start(size_pf | b, n), 1, 0, 8 * n)
  val cells_ok = same_cells($Z.inflate_cells_proved(size_pf | b, n), cells_answer)
  val @(arena_answer, _) = step_arena($Z.inflate_cells_arena_start(size_pf, $A.Arena256KiB() | b, n, 262144), 2, 0, 8 * n)
  val arena_ok = same_arena($Z.inflate_cells_proved(size_pf | b, n), arena_answer)
  val () = give_up(size_pf | b, n)
  val () = $A.cborrow_drop(fz, b)
  val () = $A.free<byte>($A.barr_to_arr($A.barr_thaw(fz)))
in
  if ~cells_ok then (let val _ = fail(name, index, "stepped: not the synchronous answer") in ~1 end)
  else if ~arena_ok then (let val _ = fail(name, index, "stepped arena: not the synchronous answer") in ~1 end)
  else calls
end

fn check_step {n:pos | n < 1048576} (name: string, index: int, stream: !held(n)): int =
  case+ load_file(stream) of
  | ~blob_none() => (let val _ = fail(name, index, "stepped: the stream cannot be loaded") in ~1 end)
  | ~blob_some(a, size_in) => step_stream(name, index, a, size_in)

(* the synchronous answer against zlib's: its output hashed and compared with the expectation e *)
fn zlib_same {c:$A.cells}{le:agz}{ne:pos} (answer: $Z.inflated_cells(c), e: !$A.arr(byte, le, ne), ne: int ne): bool =
  case+ answer of
  | ~$Z.inflated_cells_done(_, _ | out, size) => let
      val digest = $A.alloc<byte>(64)
      val a = $A.barr_to_arr(out)
      val () = $H.hash(a, size, digest)
      val () = $A.free<byte>(a)
      val ok = matches(e, ne, digest, size)
      val () = $A.free<byte>(digest)
    in ok end
  | ~$Z.inflated_cells_empty(_ | ) => false
  | ~$Z.inflated_cells_malformed() => false
  | ~$Z.inflated_cells_too_large() => false

fn zlib_case {l:agz}{n:pos | n <= 1048576}{le:agz}{ne:pos} (index: int, stream: $A.arr(byte, l, n), n: int n, e: !$A.arr(byte, le, ne), ne: int ne): bool = let
  val (size_pf | barr) = $A.barr_of_arr(stream)
  val @(fz, b) = $A.barr_freeze(barr)
  val ok = zlib_same($Z.inflate_cells_proved(size_pf | b, n), e, ne)
  val () = $A.cborrow_drop(fz, b)
  val () = $A.free<byte>($A.barr_to_arr($A.barr_thaw(fz)))
in if ok then true else fail("zlib", index, "the synchronous output is not zlib's") end

(* a stream: the synchronous output is zlib's, the stepped answers are the synchronous one, and it took more than one call *)
fn data_case (i: int): bool = let
  val stream = data_stream_path(i)
  val expect = data_expect_path(i)
  val ok = (case+ load_file(expect) of
    | ~blob_none() => fail("data", i, "the expectation cannot be loaded")
    | ~blob_some(e, ne) => let
        val zlib_ok = (case+ load_file(stream) of
          | ~blob_none() => fail("data", i, "the stream cannot be loaded")
          | ~blob_some(a, n) => zlib_case(i, a, n, e, ne))
        val () = $A.free<byte>(e)
        val calls = check_step("data", i, stream)
      in
        if calls < 0 then false
        else if calls <= 1 then fail("data", i, "stepped in one call: the stream has one block")
        else zlib_ok
      end)
  val () = held_free(stream)
  val () = held_free(expect)
in ok end

fun run_data {i,n:nat | i <= n} .<n - i>. (i: int i, n: int n, bad: int): int =
  if i >= n then bad
  else run_data(i + 1, n, if data_case(i) then bad else bad + 1)

implement main0 () =
  if run_data(0, DATA_COUNT, 0) = 0 then println! ("stepped: all cases pass")
  else exit_void(1)
