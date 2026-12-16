import LinkBases
import EqualityTransfer

/-! A binomial loss at every population above the critical one.
At 34, the 7-set link contributes more than the required initial value.
For subsequent steps we use the recursively inherited 7-set inequality. -/
namespace EMC.General.LinkStep
open Near
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : Nat}

theorem shifted_eight (g : Leaves.Gap33) (six : Critical.Bound6) (hn : 34 ≤ n)
    {F : Fam n} (sh : Shifted 8 F) (nf : Free 8 F)
    (ex : F (firstExterior (by omega)) = true) :
    size 8 F + binom (n-18) 7 ≤ B n 8 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  change F (firstExterior (n:=34+k) (Nat.le_trans (by decide : 11 ≤ 34)
    (Nat.le_add_right 34 k))) = true at ex
  clear hn
  induction k with
  | zero =>
    have start := ramp (by decide : 33 ≤ 33) (base33 g) loss71510 (by decide : 33 ≤ 34) sh nf ex
    exact Nat.le_trans (Nat.add_le_add_left (by decide +kernel) _) start
  | succ k ih =>
    have hd := ih (shifted_deletion sh) (deletion_free nf) ex
    have cl := closed_of_shifted sh
    have nt := noTriple_link (by omega : 33 ≤ 34+k) cl nf (first_legal (by omega)) ex
    have hl := seven_rate six (34+k) (by omega) (by omega) _ (shifted_link sh)
      (link_free cl nf (by omega)) nt
    have s := size_split F 7
    have p := B_pascal (34+k) 7 (by omega)
    change size 8 F = size 8 (deletion F) + size 7 (link F) at s
    change B (34+(k+1)) 8 = B (34+k) 8 + B (34+k) 7 at p
    change size 7 (link F) + binom (34+k-18) 6 ≤ B (34+k) 7 at hl
    rw [show 34+(k+1)-18=(34+k-18)+1 by omega,
      show binom ((34+k-18)+1) 7 = binom (34+k-18) 7 + binom (34+k-18) 6 from rfl]
    omega

theorem general_eight (g : Leaves.Gap33) (six : Critical.Bound6) (hn : 34 ≤ n)
    {F : Sets.System n} (hu : Sets.Uniform F) (nf : Sets.NoMatching F)
    (nc : ¬Sets.ThreeCover F) :
    Sets.cardinal F + binom (n-18) 7 ≤ B n 8 := by
  apply Sets.transfer_deficit (k:=n-18) (by omega) (binom_pos (by omega)) (Nat.le_refl _)
    _ hu nf nc
  intro G sh ng e me miss
  have ex := sh _ _ (first_legal (by omega)) me (first_earlier (by omega) me.1 miss)
  exact shifted_eight g six hn sh ng ex

end EMC.General.LinkStep

namespace Erdos1020.Eight
open EMC EMC.U.Projection.Concrete EMC.U.Projection.Concrete.FromFinset Finset
variable {n : ℕ} {F : Finset (Finset (Fin n))}

def gap (n : ℕ) := if n = 33 then 474 else (n-18).choose 7

theorem strong_deficit (six : General.Critical.Bound6) (seven : General.Critical.Bound7)
    (hn : 33 ≤ n) (hu : ∀ a ∈ F, a.card = 8) (hf : ¬ F.HasHypergraphMatching 4)
    (nc : ∀ T : Finset (Fin n), T.card = 3 → ∃ a ∈ F, Disjoint a T) :
    F.card + gap n ≤ n.choose 8 - (n-3).choose 8 := by
  by_cases eq : n = 33
  · subst n
    rw [show gap 33 = min ((33-18 : ℕ).choose 7) (474 + (33-33)*71510) by decide +kernel]
    exact deficit_of_bounds six seven hn hu hf nc
  have h := General.LinkStep.general_eight (Blocks.gap33 six seven) six (by omega : 34 ≤ n)
    (uniform hu) (no_four ((matching_iff hu).mpr hf)) (no_cover_transfer nc)
  simpa only [number hu,General.B,binom_eq,gap,ite_eq_right eq] using h

end Erdos1020.Eight
#print axioms EMC.General.LinkStep.general_eight
#print axioms Erdos1020.Eight.strong_deficit
