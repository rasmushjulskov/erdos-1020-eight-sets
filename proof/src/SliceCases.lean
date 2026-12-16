import SliceDeletion
import SliceLink
import Next38

/-! Spectral refinements of the two remaining finite tests at rank nine.
A counterexample at 38 has an uncovered link as well as an uncovered deletion. -/
namespace Erdos1020.FourBounds
open Finset Four Four.Next Erdos1020Proof Exterior Slice
open EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

structure Critical37 (F : Family 37) : Prop extends DenseNine F where
  exterior_bound : 8358900 ≤ (outs F).card
  deletion_bound : 6871598 ≤ (outs (part F false)).card
  deletion_strip : Block.Filled (part F false) 9 4 8
  missing : 2044494 ≤ (holes (part F true) 7).card
  cross : (part F true).card + 2044494 ≤ 16376184 + (outs (part F true)).card
  dichotomy : LargeCover (part F true) ∨
    ((part F true).card ≤ 14331690 ∧ 57620675 ≤ (part F false).card)

theorem critical37 {F : Family 37} (h : DenseNine F) : Critical37 F := by
  have g := h.obs.game
  have sz := h.size
  have dg := drop_game (k:=6) g (by decide)
  have lg := last_game (k:=6) g (by decide)
  have ext := card_pos.mp (show 0 < (outs F).card from lt_of_lt_of_le (by decide) h.many)
  have de := card_pos.mp (show 0 < (outs (part F false)).card from
    lt_of_lt_of_le (by decide) h.lower_exterior)
  have ee := deletion36 dg de h.deletion_min
  have cost := cross36 g ee
  have bound := from_holes lg (by decide) (cost.trans (hole_count _ _))
  change (part F true).card + 2044494 ≤ star 36 8 + (outs (part F true)).card at bound
  rw [show star 36 8 = 16376184 by decide +kernel] at bound
  refine ⟨h,wide_37 g ext ?_,ee,?_,cost,bound,?_⟩
  · rw [show star 37 9 = 71952364 by decide +kernel]; omega
  · apply Block.fills dg (by decide) (by decide)
    rw [show Block.densePrefix 36 9 4 8 = 6145975 by decide +kernel]
    omega
  · by_cases s : (outs (part F true)).Nonempty
    · exact Or.inl ((lg.has_core (by decide) s).large (by decide))
    · rw [not_nonempty_iff_eq_empty.mp s,card_empty] at bound
      have split := split_card F
      exact Or.inr ⟨by omega,by omega⟩

structure Critical38 (F : Family 38) : Prop extends Test38 F where
  exterior_bound : 11149928 ≤ (outs F).card
  deletion_bound : 9414269 ≤ (outs (part F false)).card
  deletion_strip : Block.Filled (part F false) 9 4 8
  missing : 2663785 ≤ (holes (part F true) 7).card
  cross : (part F true).card + 2663785 ≤ 20451816 + (outs (part F true)).card
  link_exterior : 987918 ≤ (outs (part F true)).card
  uncovered : LargeCover (part F true)

theorem critical38 {F : Family 38} (h : Test38 F) : Critical38 F := by
  have g := h.game
  have sz := h.size
  have dg := drop_game (k:=6) g (by decide)
  have lg := last_game (k:=6) g (by decide)
  have ext := card_pos.mp (show 0 < (outs F).card from lt_of_lt_of_le (by decide) h.exterior)
  have de := card_pos.mp (show 0 < (outs (part F false)).card from
    lt_of_lt_of_le (by decide) h.deletion_exterior)
  have ee := deletion37 dg de h.deletion_min
  have cost := cross37 g ee
  have bound := from_holes lg (by decide) (cost.trans (hole_count _ _))
  change (part F true).card + 2663785 ≤ star 37 8 + (outs (part F true)).card at bound
  rw [show star 37 8 = 20451816 by decide +kernel] at bound
  have small := h.link_min
  have count : 987918 ≤ (outs (part F true)).card := by omega
  refine ⟨h,wide_38 g ext ?_,ee,?_,cost,bound,count,?_⟩
  · rw [show star 38 9 = 92404180 by decide +kernel]; omega
  · apply Block.fills dg (by decide) (by decide)
    rw [show Block.densePrefix 37 9 4 8 = 7410502 by decide +kernel]
    omega
  · exact (lg.has_core (by decide) (card_pos.mp (by omega))).large (by decide)

theorem critical37_iff (six : SixAt25) (seven : SevenAt29) :
    (∀ n : ℕ, 35 ≤ n → f n 9 4 = max (Nat.choose 35 9) (n.choose 9 - (n-4+1).choose 9)) ↔
      (∀ F : Family 37, ¬ Critical37 F) := by
  rw [dense_iff six seven]
  exact ⟨fun h F x => h F x.toDenseNine,fun h F x => h F (critical37 x)⟩

theorem critical38_iff (six : SixAt25) (seven : SevenAt29) :
    f 38 9 4 = 92404180 ↔ ∀ F : Family 38, ¬ Critical38 F := by
  rw [test38_iff six seven]
  exact ⟨fun h F x => h F x.toTest38,fun h F x => h F (critical38 x)⟩

end Erdos1020.FourBounds
#print axioms Erdos1020.FourBounds.critical37
#print axioms Erdos1020.FourBounds.critical38
#print axioms Erdos1020.FourBounds.critical37_iff
#print axioms Erdos1020.FourBounds.critical38_iff
