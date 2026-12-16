import Lean.Elab.Term

/-! Compact input syntax for large natural number literals. The
elaborator only constructs literal natural numbers. It never constructs
proofs. Pairs in the string are (digit index, value) in base 2^64. -/
namespace EMC.U.Projection.Concrete
open Lean
private def combine (xs : Array (Nat × Nat)) (lo hi : Nat) : Nat :=
  if lo < hi then
    if hi = lo+1 then xs[lo]!.2
    else
      let mid := (lo+hi)/2
      combine xs lo mid + (combine xs mid hi <<< (64*(xs[mid]!.1-xs[lo]!.1)))
  else 0
termination_by hi-lo
decreasing_by all_goals omega

private def pairs : List String → Array (Nat × Nat) → Option (Array (Nat × Nat))
  | [], a => some a
  | i::v::xs,a => do
    let j ← i.toNat?
    let n ← v.toNat?
    guard (j < 18729 && n < 18446744073709551616)
    guard (a.isEmpty || a.back!.1 < j)
    pairs xs (a.push (j,n))
  | _,_ => none
elab "digits64% " data:str : term => do
  let some xs := pairs (data.getString.splitOn " ") #[] | throwError "expected increasing index/value pairs"
  let value := combine xs 0 xs.size <<< (64*xs[0]!.1)
  pure (mkRawNatLit value)
end EMC.U.Projection.Concrete
