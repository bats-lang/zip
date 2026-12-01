#include "share/atspre_staload.hats"
#use array as A
#use arith as AR
staload Z = "zip/src/lib.sats"

(* a state of the resumable inflate let go without inflating_free (keyword: inflate-step) *)
fn _leak {cs:$A.cells} (state: $Z.inflating(cs, false)): void = ()

implement main0 () = ()
