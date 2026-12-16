import SliceHoles
import SliceValue30_8_7
import SliceValue34_9_8
import SliceValue35_9_8

/-! Lower bounds on the number of exterior edges of a shifted family
at least as large as the family meeting three fixed points. -/
namespace Erdos1020.Slice
open Finset Four Four.Next Erdos1020Proof Exterior
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n l : ℕ} {a : Edge n} {F : Family n} {f : ℕ → ℤ}
  {W Gd d z : ℤ} {vs : Factors}

theorem weight_lower (G : Game F (l+1)) (cap : 4*(l+1) ≤ n)
    (sign : ∀ i : Fin (l+1), i.val < l → 0 ≤ f i) (pos : 0 ≤ f 0)
    (ha : a ∈ outs F) :
    (((n-3-(l+1)).choose l : ℕ) : ℤ) * f 0 ≤ ∑ p ∈ holes F l, f (p.2 ∩ a).card := by
  obtain ⟨ma,oa⟩ := mem_filter.mp ha
  have ca := G.uniform _ ma
  have lower := disjoint_count (l:=l) (by omega) (outside_avoids _ oa)
    (by omega) (G.blocks ma)
  rw [ca] at lower
  have q := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr lower) pos
  refine q.trans ?_
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_le_sum
  intro p hp
  split
  · next dis => rw [disjoint_iff_inter_eq_empty.mp dis,card_empty]
  · have h := proper_overlap G ha hp
    exact sign ⟨_,Nat.lt_succ_of_lt h⟩ h

theorem wide (G : Game F (l+1)) (cap : 4*(l+1) ≤ n)
    (ex : (outs F).Nonempty) (big : star n (l+1) ≤ F.card)
    (cert : Certificate (n-3) (l+1) l f W Gd d vs)
    (sign : ∀ i : Fin (l+1), i.val < l → 0 ≤ f i) (pos : 0 ≤ f 0)
    (ok : Cutoff ((n-3).choose (l+1)) ((n-3).choose l)
      ((((n-3-(l+1)).choose l : ℕ) : ℤ) * f 0) W Gd z) :
    z < (outs F).card := by
  have q := from_holes G (by omega) (hole_count F l)
  exact large (H:=holes F l) cert ok (pool_card (by omega)) (outside G)
    (segment_count (by omega)) (filter_subset _ _)
    (fun _ m => weight_lower G cap sign pos m) ex (by omega)

theorem wide_37 {F : Family 37} (G : Game F 9) (ex : (outs F).Nonempty)
    (big : star 37 9 ≤ F.card) : 8358900 ≤ (outs F).card := by
  have h := wide (z:=8358899) G (by decide) ex big Value34_9_8.gram_cert
    Value34_9_8.sign (by decide +kernel) (by constructor <;> decide +kernel)
  omega

theorem wide_38 {F : Family 38} (G : Game F 9) (ex : (outs F).Nonempty)
    (big : star 38 9 ≤ F.card) : 11149928 ≤ (outs F).card := by
  have h := wide (z:=11149927) G (by decide) ex big Value35_9_8.gram_cert
    Value35_9_8.sign (by decide +kernel) (by constructor <;> decide +kernel)
  omega

theorem wide_33 {F : Family 33} (G : Game F 8) (ex : (outs F).Nonempty)
    (big : star 33 8 ≤ F.card) : 943732 ≤ (outs F).card := by
  have h := wide (z:=943731) G (by decide) ex big Value30_8_7.gram_cert
    Value30_8_7.sign (by decide +kernel) (by constructor <;> decide +kernel)
  omega

end Erdos1020.Slice
#print axioms Erdos1020.Slice.wide_37
#print axioms Erdos1020.Slice.wide_38
#print axioms Erdos1020.Slice.wide_33
