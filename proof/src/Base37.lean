import From33
import Tree37_119

namespace EMC.General

theorem strict37 : Strict 37 (firstExterior (by decide)) := by
  intro F sh nf fe
  exact Tree37.branch3058 sh nf fe (by intro e he; contradiction)

theorem exact37 : Exact 37 8 :=
  exact_of_strict (by decide) (by decide +kernel)
    (by rw [edges,mem_picks]; decide +kernel) strict37

end EMC.General

namespace EMC.Sets
open General

theorem from_37 (n : Nat) (hn : 37 ≤ n) : Result n :=
  result_of_lists (exact_max (by omega) (raise_exact (by decide) exact37 n hn))

end EMC.Sets
