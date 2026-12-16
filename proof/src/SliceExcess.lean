import SliceBounds

/-! A separation test allowing a prescribed excess over the three-point
construction. The ratio used to majorize the number of holes is rational. -/
namespace Erdos1020.Slice
open Finset Four Four.Next Erdos1020Proof Exterior
set_option maxHeartbeats 8200000
set_option maxRecDepth 8192

structure Margin (N M L W G z δ a b : ℤ) : Prop where
  n : 0 < N
  m : 0 < M
  w : 0 ≤ W
  g : 0 ≤ G
  scale : 0 < a
  bound : z ≤ N
  cap : 2*(z-δ) ≤ 3*M
  sign : 0 ≤ M*L-(z-δ)*W
  leading : b*G ≤ a*N*W^2
  slope : b*G*(N+3*M+δ-2*z) ≤ 2*a*N*W*(M*L-(z-δ)*W)
  gap : b*G*(3*M-(z-δ))*(N-z) < a*N*(M*L-(z-δ)*W)^2

variable {N M L W G z δ a b e h t : ℤ}

theorem apart (ok : Margin N M L W G z δ a b) (le : e ≤ z) :
    b*G*(3*M-(e-δ))*(N-e) < a*N*(M*L-(e-δ)*W)^2 := by
  have p := mul_le_mul_of_nonneg_left ok.slope (sub_nonneg.mpr le)
  have q := mul_le_mul_of_nonneg_left ok.leading (sq_nonneg (z-e))
  linarith only [p,q,ok.gap]

theorem beyond (ok : Margin N M L W G z δ a b)
    (lo : 0 < e) (he : h ≤ e-δ) (loss : e*L ≤ t)
    (ratio : e ≤ z → a*(e-δ) ≤ b*e)
    (variance : N*(M*t-h*(e*W))^2 ≤ h*(3*M-h)*(G*e*(N-e))) :
    z < e := by
  by_contra! le
  have en := le.trans ok.bound
  have pos : 0 ≤ e*(M*L-(e-δ)*W) := by
    refine mul_nonneg lo.le ?_
    have q := mul_le_mul_of_nonneg_right (sub_le_sub_left le 0) ok.w
    linarith only [q,ok.sign]
  have low : e*(M*L-(e-δ)*W) ≤ M*t-h*(e*W) := by
    have q := mul_le_mul_of_nonneg_left loss ok.m.le
    have t' := mul_le_mul_of_nonneg_right he (mul_nonneg lo.le ok.w)
    linarith only [q,t']
  have hi : h*(3*M-h) ≤ (e-δ)*(3*M-(e-δ)) := by
    have b' : 0 ≤ 3*M-(e-δ)-h := by linarith only [he,le,ok.cap]
    linarith only [mul_nonneg (sub_nonneg.mpr he) b']
  have q := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos low 2) ok.n.le).trans
    (variance.trans (mul_le_mul_of_nonneg_right hi
      (mul_nonneg (mul_nonneg ok.g lo.le) (sub_nonneg.mpr en))))
  have big := mul_le_mul_of_nonneg_left q ok.scale.le
  have x : 0 ≤ 3*M-(e-δ) := by linarith only [ok.m,ok.cap,le]
  have upper := mul_le_mul_of_nonneg_right (ratio le)
    (mul_nonneg x (mul_nonneg (mul_nonneg ok.g lo.le) (sub_nonneg.mpr en)))
  have contra := mul_lt_mul_of_pos_left (apart ok le) (mul_pos lo lo)
  linarith only [big,upper,contra]

variable {n l : ℕ} {F : Family n} {f : ℕ → ℤ}
  {d : ℤ} {vs : Factors}

theorem margin_count (game : Game F (l+1)) (cap : 4*(l+1) ≤ n)
    (ex : (outs F).Nonempty) (big : (star n (l+1) : ℤ) + δ ≤ F.card)
    (cert : Certificate (n-3) (l+1) l f W G d vs)
    (sign : ∀ i : Fin (l+1), i.val < l → 0 ≤ f i) (pos : 0 ≤ f 0)
    (ok : Margin ((n-3).choose (l+1)) ((n-3).choose l)
      ((((n-3-(l+1)).choose l : ℕ) : ℤ) * f 0) W G z δ a b)
    (ratio : ((outs F).card : ℤ) ≤ z → a*((outs F).card-δ) ≤ b*(outs F).card) :
    z < (outs F).card := by
  have sz : 3 ≤ n := by omega
  have sum : ((outs F).card : ℤ)*((((n-3-(l+1)).choose l : ℕ) : ℤ) * f 0) ≤
      ∑ p ∈ holes F l, score f (outs F) p.2 := by
    rw [← nsmul_eq_mul,← sum_const]
    unfold score
    rw [sum_comm (s:=holes F l)]
    exact sum_le_sum (fun _ m => weight_lower game cap sign pos m)
  have q := from_holes game sz (hole_count F l)
  exact beyond (h:=(holes F l).card) ok (by exact_mod_cast card_pos.mpr ex)
    (by omega) sum ratio (mixed (H:=holes F l) cert (pool_card sz) (outside game)
      (segment_count sz) (filter_subset _ _))

end Erdos1020.Slice
#print axioms Erdos1020.Slice.margin_count
