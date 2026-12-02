#include "share/atspre_staload.hats"
#use array as A
#use arith as AR
#use promise as P
staload Z = "zip/src/lib.sats"

(* A resumable inflate rides a promise chain, a step in each link, and the INFLATES of its answer is taken out of the
   promise and walked (keyword: inflate-step): the proof crosses the chain inside the payload, a vt@ype. *)
datavtype chapter = {cs:$A.cells} Chapter of ($Z.inflate_stepped(cs, false))

fn _chapter_free (c: chapter): void =
  case+ c of
  | ~Chapter(stepped) =>
    (case+ stepped of
     | ~$Z.inflate_more(state) => $Z.inflating_free(state)
     | ~$Z.inflate_cells_finished(answer) =>
       (case+ answer of
        | ~$Z.inflated_cells_done(_, _ | output, _) => $A.barr_free(output)
        | ~$Z.inflated_cells_empty(_ | ) => ()
        | ~$Z.inflated_cells_malformed() => ()
        | ~$Z.inflated_cells_too_large() => ()))

implement $P.dispose<chapter>(c) = _chapter_free(c)

(* a walk of the output: it reads cells it is given the INFLATES of *)
fn _walk {compressed,output:$A.cells}{l:agz}{size:pos}
  (inflates: $Z.INFLATES($Z.inflate_deflated(), compressed, output), output_len: $A.CLEN(output, size) | output: !$A.barr(l, size, output), size: int size): int = let
  val (_ | first) = $A.barr_get(output, 0)
in first end

(* one link of the chain: one block more, or the answer as it is *)
fn _step (c: chapter): $P.promise(chapter, $P.Chained) =
  case+ c of
  | ~Chapter(stepped) =>
    (case+ stepped of
     | ~$Z.inflate_more(state) => $P.ret<chapter>(Chapter($Z.inflate_step(state, 1)))
     | ~$Z.inflate_cells_finished(answer) => $P.ret<chapter>(Chapter($Z.inflate_cells_finished(answer))))

(* the end of the chain: the proof taken out of the promise is walked *)
fn _end (c: chapter): void =
  case+ c of
  | ~Chapter(stepped) =>
    (case+ stepped of
     | ~$Z.inflate_more(state) => $Z.inflating_free(state)
     | ~$Z.inflate_cells_finished(answer) =>
       (case+ answer of
        | ~$Z.inflated_cells_done(inflates, output_len | output, size) => let
            val _ = _walk(inflates, output_len | output, size)
          in $A.barr_free(output) end
        | ~$Z.inflated_cells_empty(_ | ) => ()
        | ~$Z.inflated_cells_malformed() => ()
        | ~$Z.inflated_cells_too_large() => ()))

fn _chain {l:agz}{n:nat | n <= 1048576}{cs:$A.cells} (size: $A.CLEN(cs, n) | compressed: !$A.cborrow(l, n, cs), n: int n): void = let
  val first = $P.ret<chapter>(Chapter($Z.inflate_cells_start(size | compressed, n)))
  val second = $P.and_then<chapter><chapter>(first, llam (c) => _step(c))
  val third = $P.and_then<chapter><chapter>(second, llam (c) => _step(c))
in $P.finish<chapter>(third, llam (c) => _end(c)) end
