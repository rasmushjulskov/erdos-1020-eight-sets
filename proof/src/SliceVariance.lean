import SliceGram

/-! A centred Cauchy bound for a subset of a finite sample. -/
namespace Erdos1020.Slice
open Finset
set_option maxHeartbeats 4200000
variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
theorem square_sum (S : Finset α) (a : α → ℤ) :
    (∑ x ∈ S, a x)^2 ≤ (S.card : ℤ)* ∑ x ∈ S, (a x)^2 := by
  have h : 0 ≤ ∑ x ∈ S, ∑ y ∈ S, ((a x)^2 - 2 * a x * a y + (a y)^2) := by
    refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
    rw [← sub_sq]
    exact sq_nonneg _
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,
    ← sum_mul] at h
  linarith only [h]

theorem covariance_arith {h r T U A B : ℤ}
    (hn : 0 ≤ h) (rn : 0 ≤ r) (ht : T^2 ≤ h*A) (hu : U^2 ≤ r*B) :
    ((h+r)*T-h*(T+U))^2 ≤ h*r*((h+r)*(A+B)-(T+U)^2) := by
  have v := mul_le_mul_of_nonneg_left ht (mul_nonneg rn (add_nonneg hn rn))
  have w := mul_le_mul_of_nonneg_left hu (mul_nonneg hn (add_nonneg hn rn))
  linarith only [v,w]

theorem covariance {V H : Finset α} (sub : H ⊆ V) (a : α → ℤ) :
    (↑V.card * (∑ x ∈ H, a x) - ↑H.card * ∑ x ∈ V, a x)^2 ≤
    (H.card : ℤ) * (↑V.card - ↑H.card) *
      (↑V.card * (∑ x ∈ V, (a x)^2) - (∑ x ∈ V, a x)^2) := by
  have h := covariance_arith (Int.natCast_nonneg H.card)
    (Int.natCast_nonneg (V \ H).card) (square_sum H a) (square_sum (V \ H) a)
  have size : (H.card : ℤ) + (V \ H).card = V.card := by
    rw [card_sdiff_of_subset sub,Int.ofNat_sub (card_le_card sub)]
    omega
  have combine (v : α → ℤ) : (∑ x ∈ H, v x) + (∑ x ∈ V \ H, v x) = ∑ x ∈ V, v x := by
    rw [add_comm,sum_sdiff sub]
  rw [size,combine a,combine (fun x => a x ^ 2)] at h
  rw [show (V.card : ℤ) - H.card = (V \ H).card by omega]
  exact h

theorem triple {S : Finset β} (size : S.card = 3) {X : Finset α}
    {H : Finset (β × α)} (sub : H ⊆ S ×ˢ X) (a : α → ℤ) :
    ((X.card : ℤ) * (∑ p ∈ H, a p.2) - (H.card : ℤ) * ∑ u ∈ X, a u)^2 ≤
    (H.card : ℤ) * (3*(X.card : ℤ)-H.card) *
      ((X.card : ℤ) * (∑ u ∈ X, (a u)^2) - (∑ u ∈ X, a u)^2) := by
  have h := covariance sub (fun p => a p.2)
  rw [card_product,size] at h
  simp only [sum_product,sum_const,nsmul_eq_mul,size,Nat.cast_mul,Nat.cast_ofNat] at h
  linarith only [h]

variable {X : Finset α} {E : Finset (Finset α)}
  {l k m : ℕ} {f : ℕ → ℤ} {W G d : ℤ} {vs : Factors}

theorem mixed (cert : Certificate m k l f W G d vs)
    (sx : X.card = m) (he : E ⊆ X.powersetCard k)
    {S : Finset β} (size : S.card = 3) {H : Finset (β × Finset α)}
    (sub : H ⊆ S ×ˢ X.powersetCard l) :
    (m.choose k : ℤ)*((m.choose l : ℤ) * (∑ p ∈ H, score f E p.2)
      - (H.card : ℤ)*(E.card*W))^2 ≤
    (H.card : ℤ) * (3*(m.choose l : ℤ)-H.card) * (G*E.card*((m.choose k : ℤ)-E.card)) := by
  have h := triple size sub (score f E)
  rw [card_powersetCard,sx,sum_score sx he cert.weight] at h
  have cap := card_le_card sub
  rw [card_product,size,card_powersetCard,sx] at cap
  have pos : 0 ≤ (H.card : ℤ) * (3*(m.choose l : ℤ)-H.card) :=
    mul_nonneg (by positivity) (by omega)
  apply (mul_le_mul_of_nonneg_left h (Int.natCast_nonneg (m.choose k))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (norm_bound cert sx he) pos

end Erdos1020.Slice
#print axioms Erdos1020.Slice.mixed
