import GeneralLayers
import Beyond09

/-! The exact count at and above the first uncovered size from 42
onwards, plus guaranteed ranges of covered families on 39 to 41 points. -/
namespace Erdos1020.Enumeration
open Finset Four Four.Next Erdos1020Proof Exterior
open EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n m : ℕ}

theorem count_nine (six : SixAt25) (seven : SevenAt29) (hn : 42 ≤ n)
    (hm : hmBound n 9 ≤ m) :
    (layer n 9 m).card = n.choose 3 * (star n 9).choose m +
      if m = hmBound n 9 then n.choose 2 * ((n-2) * (n-3).choose 9) else 0 :=
  counts (by decide) (by omega) (restricted9 six seven hn) hm

theorem early_nine (six : SixAt25) (seven : SevenAt29) (hn : 39 ≤ n) (hi : n ≤ 41)
    (hm : star n 9 < m + (if n = 39 then 216149 else if n = 40 then 1696160 else 3633641)) :
    (layer n 9 m).card = n.choose 3 * (star n 9).choose m := by
  let d := if n = 39 then 216149 else if n = 40 then 1696160 else 3633641
  have loss : Margin n 9 d := by
    rcases (by omega : n = 39 ∨ n = 40 ∨ n = 41) with rfl|rfl|rfl
    · exact loss9x39 six seven
    · exact loss9x40 six seven
    · exact loss9x41 six seven
  have sep : d ≤ (n-4).choose (9-1) := by
    rcases (by omega : n = 39 ∨ n = 40 ∨ n = 41) with rfl|rfl|rfl <;>
      unfold d <;> decide +kernel
  change star n 9 < m + d at hm
  refine covered_only (by omega) (by decide) (by omega) ?_
  intro F L large
  have := loss F L large
  omega

end Erdos1020.Enumeration
#print axioms Erdos1020.Enumeration.count_nine
#print axioms Erdos1020.Enumeration.early_nine
