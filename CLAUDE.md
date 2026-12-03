# zip

## CI is pinned

See bats-lang/repository-prototype's CLAUDE.md, "CI Pattern: every input is pinned (#269)" and "A library's check.yml is a caller of package-check.yml".

## INFLATES: what inflating an entry's data gives, as a relation (bats-lang/quire#608)

`INFLATES(kind, compressed, output)` says that an entry's data, whose array
cells are `compressed` (array's `cells`), inflates by the method `kind`
(`inflate_stored`, `inflate_deflated`, the static form of `compression`) to
the cells `output`. `inflates_functional` is its lemma: the same method and
compressed cells give the same output cells, concluded as `CELLS_EQ`.

Both methods have a constructor. `INFLATES_stored` (ZIP method 0, bytes kept as they
are) gives the cells as they are. `INFLATES_deflated` (RFC 1951) holds `BLOCKS` from
bit 0 with no output before it (next sections), and `inflates_functional` takes the
stream's one output from `blocks_functional`. Its conclusion is zip's own `CELLS_EQ`,
the old form (keyword: cells-eq): it stays one published version beside array's
`CELLS_EQ`, its source comment is the deprecation naming zip#74, which removes it and
makes `inflates_functional` conclude array's; `accept/inflates-stored-use` calls it
(`_old_cells_eq`, and `inflates_functional`'s conclusion), so an edit cannot drop it.
This piece adds new names only: no published signature changed. Proved, not tested: the relation is a
specification, so there is nothing to run; `tests/static/accept/inflates-stored-use`
uses it and `tests/static/reject/inflates-*` reject a stored entry inflating
to other cells or claimed deflated, and the lemma used for other compressed
cells, another method, or to conclude the outputs differ. The lemma is
mutation-checked (next section).

## RFC 1951 as relations: bits, the canonical code, the tables (bats-lang/zip#64; keywords: bits, huffman-code, copy-range)

`BITS(cells, p, width, value)` reads data elements least significant bit first and
`HBITS` Huffman codes most significant bit first (RFC 1951 3.1.1), both over `BIT`
(bit `p` is bit `p mod 8` of cell `p div 8`, by `BYTE_BIT`'s halving); values are at most
16 bits, so no type names 2 to the 32 (the solver is 32-bit). `CODE(lengths, sym, code,
len)` is 3.2.2: `NEXT_CODE` (next_code[len + 1] = 2 * (next_code[len] + bl_count[len]))
plus the rank among earlier symbols of the length (`COUNT_BEFORE`). `decsym_functional`
(a bit sequence decodes to one symbol) is prefix-freeness: a code of a shorter length is
below the first code of every longer length (`_shorter_below`, one bit at a time), and
two symbols of one length differ in rank (`_count_before_strict`). It needs only
`LENGTHS_FIT`'s bl_count and the lengths' bound, not that the code is not over-subscribed
(that bounds the codes, it is not what prefix-freeness rests on). `distance_range` and
`length_range` read the table rows (`LENGTH_SYMBOL`, `DISTANCE_SYMBOL`, one constructor for
each multiplier, so every index term is linear): distance 1 to 32768, length 3 to 258
(symbol 284 with 31 reaches 258; `SYMS_copy` refuses it, as the RFC has it).
Proved here, no `praxi`. Checked by the gmp solver; every lemma, private ones included, has
mutants rejected (`mutation_check.py`, next-to-last section: 277 rejected and 1 accepted
over the whole file at the window step, 228 rejected and 4 accepted over the decoders'
lemmas, 54 rejected and 0 accepted over the 18 lemmas of the fixed codes' `LENGTHS_FIT`;
the accepted ones are listed with their reasons in `tests/static/mutation_known.txt`), and `tests/static/reject` has a fixture for each
relation's constructors and each lemma (shifted claims, the table's rows, the RFC's
lengths 1, 2, 2 example in `accept/huffman-code-use`). All the relations of the RFC are
declared and proved in `src/lib.bats`: the bits and codes above, the code lengths and the dynamic
header (`CODE_LENGTHS`, `READ_LENGTHS3`, `CODE_LENGTHS_FROM`), `COPY` and the window
(`window_functional`, `window_append`, `window_copy`), `SYMS`, `SLICE`, `BLOCK`, `BLOCKS` and
`INFLATES`; the next sections say what each does. `design/rfc1951-declarations.txt` is the design
record the declarations were written from.

## Blocks: BLOCK, BLOCKS and INFLATES_deflated (bats-lang/zip#64; keyword: blocks)

`BLOCK(kind, source, p, before, after, end_bit)` is one block of the kind whose body starts
at bit `p` (after its 3 header bits): `BLOCK_stored` is 3.2.4 (skip to the byte boundary
`data_byte`, `LEN`, `NLEN` = the complement, `LEN` bytes, a `SLICE` of the source, appended to
the output so far with array's `APPEND`); `BLOCK_fixed` (3.2.6) holds `SYMS` over the fixed
codes (`FIXED_LITLEN`, `FIXED_DIST`, whose `LENGTHS_FIT` is `fixed_litlen_fit` and
`fixed_dist_fit`); `BLOCK_dynamic` (3.2.7) holds the header (`HLIT`, `HDIST`, `HCLEN`, the
code length code, `CODE_LENGTHS`) and `SYMS` over the two codes it gives. `BLOCKS(source, p, before, after)` is the blocks from bit `p` up to the one with
BFINAL 1, made by `BLOCKS_last` and `BLOCKS_next`; it holds a `BLOCKS_SIZED` with the number of
blocks, as array's `APPEND` holds an `APPEND_SIZED`, because a proof by recursion needs an
integer for its termination metric and a relation with no index gives none.
`INFLATES_deflated` is `BLOCKS` from bit 0 with no output before. `blocks_functional` (a
stream has one output), `block_functional` and `slice_functional` conclude array's
`CELLS_EQ`; `inflates_functional` still concludes zip's `CELLS_EQ` (removed by zip#74).
BTYPE 11 has no constructor. Proved here (`block_functional` and `blocks_functional` use
`syms_functional`, `code_lengths_functional` and `copy_functional` for the fixed and the
dynamic constructors); `accept/blocks-stored-use` builds the
`INFLATES` of two real streams (one final block "abc"; "ab" then "c") with every bit of
LEN and NLEN proved from the bytes, and the rejects change one fact each.

## The decoders that return the proof (bats-lang/zip#64; keyword: decoder)

`inflate_stored_proved` and `inflate_proved` read a `content_reader` of the entry's range and write a
`content_writer` (file#76), and answer `inflated(start, size_in)`: `inflated_done` carries `INFLATES`
(stored, or Deflate, of the cells the reader consumed and the cells the writer wrote), both lengths,
`FILE_READ` and `FILE_HOLDS`; `inflated_stopped` carries an `inflate_failure` (`failure_malformed`,
`failure_read`, `failure_write`, `failure_too_large`) and the fate of each handle (`reader_fate`,
`writer_fate`); `inflated_decoded_unsaved` is a decoded stream whose file could not be closed. The
in-memory forms `inflate_stored_cells_proved` and `inflate_cells_proved` take a barr (at most 1 MiB) and
answer `inflated_cells` (`done`, `empty`, `malformed`, `too_large`). The reader and writer forms are
native only (`#target native`, they name `$F`); the in-memory forms and everything under them are both
targets.

One decoding core serves all three: the input is a datavtype (a copy of the barr, or the reader with a refill)
and the output a datavtype (a 1 MiB barr, a piece of an arena of up to 16 MiB with its lend (keyword: arena-output), or a 64 KiB window with the writer and a slide), each indexed
by what it holds. The proof of a stream is built as the decoder runs: each symbol, copy and block adds
its relation (`SYMS`, `BLOCK`, `BLOCKS`), and a later read of more input is carried to the longer cells
by `EXT` (the cells so far are a prefix of the whole), so no link of the chain is rebuilt. A stored
decoder refuses a stream whose first block is not stored, as the Deflate decoder refuses BTYPE 3, a
LEN that is not the complement of NLEN and a stream that ends inside a block. The fixed code's lengths
are built by `fixed_litlen_make` and `fixed_dist_make` (runs, `RUN`), and their `LENGTHS_FIT` is the lemma
`fixed_litlen_fit` / `fixed_dist_fit` (keyword: fixed-fit): the count of each length among the runs
(`run_count_same`, `run_count_other`), then next_code and the bound at each length 1 to 15, so the tables
of a fixed block are built by `make_fitted_code`, which has no refusal. A dynamic block's lengths are
only known when read, so `make_code` decides their fit while it builds the tables and answers the proof or a refusal. Rejected and accepted by `tests/static/{accept,reject}/inflate-*`, `inflated-*` and
`reader-fate-*`; every lemma has false variants (the four accepted mutants are weaker true statements
or free variables, in `tests/static/mutation_known.txt`).

## The decoders against zlib (bats-lang/zip#64; keyword: inflate-zlib)

`tests/dynamic/inflate` (valgrind, no leaks) inflates every stream of `data/` through the four decoders
(`inflate_stored_proved`, `inflate_proved`, `inflate_stored_cells_proved`, `inflate_cells_proved`) and compares
the size and the sha256 of the output with zlib's. `data/NN.deflate` is a raw deflate stream and `data/NN.expect` is
`s|o`, zlib's sha256 and its size: `s` when every block is stored (the stored decoders must take it), `o` otherwise
(they must refuse it as malformed). The streams are zlib's (levels 0 to 9, `Z_FIXED`, `Z_FILTERED`, `Z_HUFFMAN_ONLY`,
`Z_RLE`, the 32 deflated entries of the three EPUBs in bats-lang/quire) and hand-made fixed-code streams (a copy of
length 258 at distance 1, distance 32768 and the first and last distance of every distance symbol, every length 3 to
258, a copy that overlaps itself, a copy right before the end of the block, blocks of different kinds in one stream).
`refuse/NN.deflate` are streams every decoder refuses (BTYPE 3, a LEN whose NLEN is not its complement, a stream that
ends inside a block or has no final block, a copy from before the start, distance symbol 30, a dynamic header with HLIT
30 and one with an over-subscribed code length code): the answer is the malformed constructor of each form, and
`refuse/NN.expect` the fate of the reader for the stored and the full decoder (`c` closed before its end, `e` ended); the
writer's file is closed in each. An empty stream cannot be given to the in-memory forms (a barr has at least one byte).
`tests/dynamic/inflate/generate.py` makes both directories (zlib is the reference, used as it is: bats has no deflate
compressor, and a decoder tested on streams of its own making would test nothing about RFC 1951); its expectations are
zlib's own output and it checks that zlib refuses each refusal stream. The test counts the kind of each stream's first
block and fails when a kind has none.

## An output above 1 MiB: the arena forms (bats-lang/zip#95; keyword: arena-output)

`inflate_cells_proved` returns its output in one `barr_alloc(1048576)` buffer, and array's `barr_alloc` takes at most 1 MiB on
purpose (fragmentation), so it answers `inflated_cells_too_large` for a larger entry. `inflate_cells_arena_proved` and
`inflate_stored_cells_arena_proved` are additive forms beside them (the old forms keep their types and `tests/dynamic/inflate`
and `tests/static/accept/inflate-cells-use` call them): they take `size: CLEN(cs, n), class: ARENA_CLASS(max) | compressed, n, max`
and make the output in an arena of the class the caller names (array's `arena_create_class`, `Arena64KiB` to `Arena16MiB`; the
caller knows the entry's size from the central directory and chooses with `arena_class_of`). The whole arena is one piece, lent as
a barr by `barr_of_arrx`, and the sink that holds it (`sink_arena`, beside `sink_memory`, with `sink_arena_overflow`) carries the
lend (`arrx_lent`) and the arena, so the barr that comes out of the decoder is proved to be the one that went in. Nothing in array
changed: `barr`, `CLEN`, `APPEND` and `barr_get` do not have the 1 MiB bound, only `barr_alloc` has.

The proof of the cells is the one of `inflate_cells_proved`: the same decoder core runs on the sink (`sink_get` and `sink_put` have
a case for each sink; `memory_sink_get` takes the buffer's size and `put_cell` is the step both sinks share), and `INFLATES`
is concluded from the `BLOCKS_DONE` the loop returns. What differs is the shape of the answer, because a piece of an arena cannot be
cut to the size of the output (array has no split for an `arr`): `inflated_arena_done` carries `CLEN(output, size)`, `APPEND(output, junk, buffer)`,
the lend, the arena (`arena(byte, la, max, max, 1)`) and the barr of `max` bytes, so the cells of the output are a prefix of
the buffer's. `inflated_arena_get` reads cell `i < size` and concludes `NTH(output, i, v)`; `inflated_arena_release` gives the piece back, returns it to the arena
and destroys the arena. `empty`, `malformed` and `too_large` (the output is over `max`, or the data is over the largest class) are as for
the old forms, and `no_memory` is an arena that could not be had. The compressed data is copied into a piece of an arena of its own
class (`arena_class_of`), so it is not bounded by 1 MiB either. `memory_inflate` and `arena_inflate` each match all four sinks
that have the index `true`; the arms for the other form's sinks cannot be reached (the sink is made in the function) and give back
what they hold.

Tested: `tests/dynamic/inflate` (valgrind, no leaks) inflates `large/00.deflate` (one fixed block of 320 literals and 20320 copies of
length 258 at distance 320, 51135 bytes in, 5 MiB out; `generate.py` makes it and asserts that zlib inflates it to the closed form
`(i mod 320) mod 251`) with the full decoder in a 16 MiB arena and compares every cell with the closed form through `inflated_arena_get`, gets
`too_large` from a 1 MiB arena and `malformed` from the stored decoder; and a stored stream of 21 blocks, 1310885 bytes in and 1310780 out (above 1 MiB,
built in an arena of the test), through the stored decoder, every cell compared (the test runs under
`tests/dynamic/run.sh`'s `timeout 300` and valgrind, so the passes over 5 MiB are kept to one). `tests/static/accept/inflate-arena-use` matches every answer.
The 1 MiB forms are removed by bats-lang/zip#96 (p2) once every dependent has moved to these.

## A resumable inflate (bats-lang/zip#101; keyword: inflate-step)

The in-memory forms decode a whole stream in one call, so an app that inflates a large chapter blocks its thread for the
call. The resumable forms cut the same decode at the boundaries of the blocks, the cut `blocks_loop` already has: the
state (`inflating`) holds the copy of the compressed data, the output so far and `BLOCKS_PREFIX` of the blocks read, and a
step reads at most the number of blocks it is given and answers the state again or the answer of the synchronous form,
with the same `INFLATES` (the proof is the one `blocks_loop` builds, `BLOCK_NEXT` for one block). The state is a
`vt@ype`, so it rides a promise as it is (research: reports/quire-849-async-proof.md, "(b1)"): no change to promise.
Decisions:

* One state type, indexed by the form (`false` the 1 MiB form, `true` the arena form), so one step serves both and a
  match on the answer of one form has no arm for the other's (the index rules it out).
* The state is a `#pub datavtype`, not an abstract type: `assume` is refused in a package that is not unsafe, so its
  fields are public types, and `EXT`, `BLOCK_STEP` and `BLOCKS_PREFIX` became public with it. Building a state by hand
  needs the proofs a decode builds, so nothing is forged by it.
* The state is linear: it is stepped or given to `inflating_free`, never dropped or used after either
  (`tests/static/reject/inflate-step-state-*`).
* A step is bounded in blocks, not in time: one deflate block can be large (a stored block is up to 65535 bytes).
* Additive: the synchronous forms keep their types and now run the same start and answer code (`memory_state`,
  `memory_answer`, `arena_state`, `arena_answer`) with `blocks_loop`.

Proved: the answer's `INFLATES` (the lemma `block_next_from`, mutation-checked: 9 mutants rejected, 0 accepted).
Tested: `tests/dynamic/stepped` (valgrind, no leaks) steps streams of several blocks made by zlib (`generate.py`: stored,
fixed, dynamic, and all three in one stream) one block a call with the 1 MiB form and two a call with the arena form,
compares each answer with the synchronous `inflate_cells_proved` of the same stream, and that one with zlib's output, and
gives up a state of each form before its end. It is a package of its own because `tests/dynamic/inflate` under valgrind
is near `run.sh`'s limit of 300 s. `tests/static/accept/inflate-step-promise` carries the state through a promise chain
(a step in each link) and walks the `INFLATES` taken out of it; `reject/inflate-step-promise-no-inflates` walks a payload
that has none.

## The speed of inflate_cells_proved in wasm (bats-lang/zip#64; keyword: inflate-speed)

`tests/wasm/inflate-speed` is a test-only package (never published; `unsafe = true` only to take the stream's bytes from
the host through the module's memory) built as `bats build --only release --only wasm`; `run.mjs` (Node) writes the
compressed chapter into the room `bats_inflate_prepare` gives and times only `bats_inflate_run` with `performance.now()`:
one warm-up and five runs, the median reported, the output's size and sha256 checked against zlib's. The chapter is exactly
1048576 bytes of output (the XHTML of the three EPUBs' chapters, repeated and cut), deflated by zlib at level 6 to 336388
bytes (`generate.py` makes it). Measured on 2026-10-27 (Node v22.22.0, Intel Xeon 2.10 GHz, Linux 6.18, a shared machine):
five runs 166.1, 170.8, 176.5, 194.8 and 188.0 ms, **median 176.5 ms**. The module imports nothing (no symbol of file). Node is v22.22.0, the one on the machine: zip has no
`.nvmrc`, because its CI runs no Node (`tests/wasm/inflate-speed` is run by hand, and no workflow of this repository runs it or any Node), so no pin is
there to follow; the harness uses only `WebAssembly`, `performance.now()`, `node:fs` and `node:os`.

## The lemmas are mutation-checked under the infinite-precision solver (bats-lang/quire#594)

The 32-bit solver can make a proof's context contradictory, so a lemma proves
nothing while every other check is green. Every lemma of `src/lib.bats` (at this head, the public ones: `bit_functional`,
`bits_functional`, `hbits_functional`, `bl_count_functional`, `next_code_functional`,
`code_functional`, `decsym_functional`, `distance_range`, `length_range`,
`fixed_litlen_fit`, `fixed_dist_fit`, `code_lengths_functional`, `read_lengths3_functional`,
`code_lengths_from_functional`, `copy_functional`, `syms_functional`, `slice_functional`,
`block_functional`, `blocks_functional`, `window_functional`, `window_append`, `window_copy`,
`bits_in_prefix`, `hbits_in_prefix`, `buffer_nth`, `inflates_functional`, the lemma
constructors `CODE_LENGTHS_*`, `SYMS_*` and `BLOCKS_*`, and the private `prfun`/`prfn` under
them; `CELLS_EQ`, `INFLATES` and the other relations are dataprops, `prval ... fold@` is not a
lemma) is checked with false variants of its statement, which the
compiler must reject: quire's `tests/static/mutation_check.py`, from a clone of
bats-lang/quire, with the GMP build of ATS2 as `--ats-home` (CI's solver: the
bats setup action runs `bats ats2 install`). Every control is accepted and every
mutant rejected. An accepted mutant is a vacuous lemma (file it as a p1) or an
equivalent mutant listed with its reason in `tests/static/mutation_known.txt`;
a lemma concluding `[false] void` has no false variant and gets a reject fixture
in `tests/static/reject` instead (run by `tests/static/run.sh` in CI). A new
lemma, or a new constructor of `INFLATES` that changes a lemma's body, is run through
the checker again (the runs at this head: 277 rejected and 1 accepted over the whole file at
the window step, 228 rejected and 4 accepted over the decoders' lemmas in 24 shards, 54 rejected
and 0 accepted over the 18 lemmas of the fixed codes in 6 shards, 0 broken and 0 controls failed
in each):

```
BATS_CHECK="bats check --repository REPO" python3 -B -I quire/tests/static/mutation_check.py \
  --root . --run WORK --ats-home GMP_HOME/.bats/ats2 --inplace \
  --known tests/static/mutation_known.txt src/lib.bats
```

`WORK` is a copy of the checkout that `bats check` has already passed (its
`build/` kept); the checkout itself is not written.

## plain-case: every match is case+ (bats-lang/zip#82)

A plain `case` (or `case-`) is not checked for exhaustiveness, so a choice could lose a case unseen. `src/plain_case.bats` is
the check, written in Bats and run by `bats test` (`test_every_match_is_case_plus`): it walks `src/` and `tests/` (entries in
name order), drops comments (nested), `//` comments, strings and inline C blocks from each `.bats` file, and prints every line
left with a plain `case` as `path:line: text`; any such line fails the test. It replaced a Python heredoc at the end of
`tests/static/run.sh` and reports the same lines (compared on a tree with a plain `case` in code, `case-`, and the same words
in a comment, a string, an inline C block and a `//` comment). `test_planted_plain_case_is_the_one_reported` runs it on
`tests/static/plain-case-planted.txt` (not a `.bats` file, so the tree scan skips it): of five plantings only the one in code
is reported. The whole scan, `#use file` included, is inside the `$UNITTEST.run(native)` block, which only `bats check` and `bats test` emit, so a dependent's wasm build neither compiles the module nor reaches file (a `#target native` line keeps nothing out of a wasm build: file's `fcntl.h` is not found; bats-lang/bridge#300). A directory is told from a file by `dir_read`
(the locked file has no `file_info`), so a symbolic link to a directory is followed; a path longer than the 64 levels of the
walk is reported, not entered.
