import SliceVariance

/-! A quadratic separation test. All constants are integers, including
the weights used for the intersection matrix. -/
namespace Erdos1020.Slice
open Finset
set_option maxHeartbeats 6000000

structure Cutoff (N M L W G z : ℤ) : Prop where
  n : 0 < N
  m : 0 < M
  w : 0 ≤ W
  g : 0 ≤ G
  bound : z ≤ N
  cap : 2*z ≤ 3*M
  sign : 0 ≤ M*L-z*W
  leading : G ≤ N*W^2
  slope : G*(N+3*M-2*z) ≤ 2*N*W*(M*L-z*W)
  gap : G*(3*M-z)*(N-z) < N*(M*L-z*W)^2

variable {N M L W G z e h t : ℤ}

theorem separation (ok : Cutoff N M L W G z) (le : e ≤ z) :
    G*(3*M-e)*(N-e) < N*(M*L-e*W)^2 := by
  have p := mul_le_mul_of_nonneg_left ok.slope (sub_nonneg.mpr le)
  have q := mul_le_mul_of_nonneg_left ok.leading (sq_nonneg (z-e))
  linarith only [p,q,ok.gap]

theorem exclude (ok : Cutoff N M L W G z)
    (lo : 0 < e) (he : h ≤ e) (loss : e*L ≤ t)
    (variance : N*(M*t-h*(e*W))^2 ≤ h*(3*M-h)*(G*e*(N-e))) :
    z < e := by
  by_contra! le
  have en := le.trans ok.bound
  have pos : 0 ≤ e*(M*L-e*W) := by
    refine mul_nonneg lo.le ?_
    have q := mul_le_mul_of_nonneg_right le ok.w
    linarith only [q,ok.sign]
  have low : e*(M*L-e*W) ≤ M*t-h*(e*W) := by
    have q := mul_le_mul_of_nonneg_left loss ok.m.le
    have t' := mul_le_mul_of_nonneg_right he (mul_nonneg lo.le ok.w)
    linarith only [q,t']
  have hi : h*(3*M-h) ≤ e*(3*M-e) := by
    have b : 0 ≤ 3*M-e-h := by linarith only [he,le,ok.cap]
    linarith only [mul_nonneg (sub_nonneg.mpr he) b]
  have b := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos low 2) ok.n.le).trans
    (variance.trans (mul_le_mul_of_nonneg_right hi
      (mul_nonneg (mul_nonneg ok.g lo.le) (sub_nonneg.mpr en))))
  have contra := mul_lt_mul_of_pos_left (separation ok le) (mul_pos lo lo)
  linarith only [b,contra]

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {X : Finset α} {E : Finset (Finset α)} {S : Finset β} {H : Finset (β × Finset α)}
  {l k m : ℕ} {f : ℕ → ℤ} {d : ℤ} {vs : Factors}

theorem large (cert : Certificate m k l f W G d vs)
    (ok : Cutoff (m.choose k) (m.choose l) L W G z)
    (sx : X.card = m) (he : E ⊆ X.powersetCard k)
    (size : S.card = 3) (sub : H ⊆ S ×ˢ X.powersetCard l)
    (loss : ∀ a ∈ E, L ≤ ∑ p ∈ H, f (p.2 ∩ a).card)
    (ex : E.Nonempty) (small : H.card ≤ E.card) :
    z < E.card := by
  have sum : (E.card : ℤ)*L ≤ ∑ p ∈ H, score f E p.2 := by
    rw [← nsmul_eq_mul,← sum_const]
    unfold score
    rw [sum_comm (s:=H)]
    exact sum_le_sum loss
  exact exclude ok (by exact_mod_cast card_pos.mpr ex)
    (by exact_mod_cast small) sum (mixed cert sx he size sub)

end Erdos1020.Slice
#print axioms Erdos1020.Slice.large
