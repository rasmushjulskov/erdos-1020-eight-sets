import From33
import Eight11

namespace EMC.General

theorem strict38 : Strict 38 (firstExterior (by decide)) := by
  intro F sh nf fe
  exact EightTree.branch495 sh nf fe (by intro e he; contradiction)

theorem exact38 : Exact 38 8 :=
  exact_of_strict (by decide) (by decide +kernel)
    (by rw [edges,mem_picks]; decide +kernel) strict38

end EMC.General

namespace EMC.Sets
open General

theorem from_38 (n : Nat) (hn : 38 ≤ n) : Result n :=
  result_of_lists (exact_max (by omega) (raise_exact (by decide) exact38 n hn))

end EMC.Sets
