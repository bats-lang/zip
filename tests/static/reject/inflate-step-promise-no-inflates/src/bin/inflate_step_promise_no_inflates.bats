#include "share/atspre_staload.hats"
#use array as A
#use arith as AR
#use promise as P
staload Z = "zip/src/lib.sats"

(* a payload with an output and its length but no INFLATES, taken out of a promise and walked *)
datavtype unproved = {output:$A.cells}{l:agz}{size:pos} Unproved of ($A.CLEN(output, size) | $A.barr(l, size, output), int size)

implement $P.dispose<unproved>(u) = case+ u of ~Unproved(_ | output, _) => $A.barr_free(output)

fn _walk {compressed,output:$A.cells}{l:agz}{size:pos}
  (inflates: $Z.INFLATES($Z.inflate_deflated(), compressed, output), output_len: $A.CLEN(output, size) | output: !$A.barr(l, size, output), size: int size): int = let
  val (_ | first) = $A.barr_get(output, 0)
in first end

fn _end (u: unproved): void =
  case+ u of
  | ~Unproved(output_len | output, size) => let
      val _ = _walk(output_len, output_len | output, size)
    in $A.barr_free(output) end

fn _chain (p: $P.promise(unproved, $P.Chained)): void = $P.finish<unproved>(p, llam (u) => _end(u))

implement main0 () = ()
