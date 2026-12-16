import Ledger

namespace EMC.U.Projection.Pricing
set_option maxHeartbeats 130000000
set_option maxRecDepth 150000
set_option Elab.async false
theorem canonical : quotes.all (fun q => packed (plan q.key) == q.key) = true := by decide +kernel

theorem canonical_at (i : Nat) :
    packed (plan (atQuote i).key) = (atQuote i).key := by
  unfold atQuote
  cases h : pages[i / 64]? with
  | none =>
    simp only [Option.getD_none,List.getElem?_nil]
    decide +kernel
  | some xs =>
    rw [Option.getD_some]
    cases e : xs[i%64]? with
    | none => decide +kernel
    | some q =>
      have mem : q ∈ quotes := by
        rw [← pages_ok]
        exact List.mem_flatten.mpr ⟨xs,List.mem_of_getElem? h,List.mem_of_getElem? e⟩
      exact eq_of_beq (List.all_eq_true.mp canonical q mem)
end EMC.U.Projection.Pricing
#print axioms EMC.U.Projection.Pricing.canonical_at
