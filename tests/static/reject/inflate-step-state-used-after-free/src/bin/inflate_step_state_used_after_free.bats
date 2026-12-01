#include "share/atspre_staload.hats"
#use array as A
#use arith as AR
staload Z = "zip/src/lib.sats"

(* a state of the resumable inflate stepped after inflating_free took it (keyword: inflate-step) *)
fn _after {cs:$A.cells} (state: $Z.inflating(cs, true)): $Z.inflate_stepped(cs, true) = let
  val () = $Z.inflating_free(state)
in $Z.inflate_step(state, 1) end

implement main0 () = ()
