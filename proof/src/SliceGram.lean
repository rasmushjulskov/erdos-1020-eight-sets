import SliceKernel
import Mathlib.Tactic.Ring

/-! A finite certificate for a norm bound on a rectangular intersection
matrix. Its verification uses sums of integer squares. -/
namespace Erdos1020.Slice
open Finset
set_option maxHeartbeats 4800000
variable {α : Type} [DecidableEq α] {X : Finset α} {E : Finset (Finset α)}
  {l k m : ℕ} {f : ℕ → ℤ} {W G d : ℤ}

abbrev Factors := List (ℕ × (ℕ → ℤ))

def gram : Factors → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | (c,v) :: vs, i, j => (c:ℤ) * (v i * v j) + gram vs i j

def score (f : ℕ → ℤ) (E : Finset (Finset α)) (u : Finset α) :=
  ∑ a ∈ E, f (u ∩ a).card

theorem positive (vs : Factors) (E : Finset (Finset α)) (u : Finset α) :
    0 ≤ ∑ a ∈ E, ∑ b ∈ E, gram vs (u ∩ a).card (u ∩ b).card := by
  induction vs with
  | nil => simp [gram]
  | cons p vs ih =>
    obtain ⟨c,v⟩ := p
    simp only [gram,sum_add_distrib]
    apply add_nonneg _ ih
    rw [sum_comm]
    simpa only [score,sq,mul_sum,sum_mul,mul_assoc] using
      mul_nonneg (Int.natCast_nonneg c) (sq_nonneg (score v E u))

theorem exchange (X : Finset α) (E : Finset (Finset α)) (l : ℕ) (h : ℕ → ℕ → ℤ) :
    ∑ a ∈ E, ∑ b ∈ E, kernel X a b l h =
      ∑ u ∈ X.powersetCard l, ∑ a ∈ E, ∑ b ∈ E, h (u ∩ a).card (u ∩ b).card := by
  unfold kernel
  rw [sum_comm (s:=X.powersetCard l)]
  exact sum_congr rfl fun _ _ => sum_comm

def product (f : ℕ → ℤ) (i j : ℕ) : ℤ := f i * f j

theorem sum_score (sx : X.card = m) (he : E ⊆ X.powersetCard k)
    (w : single m k l f = W) :
    ∑ u ∈ X.powersetCard l, score f E u = E.card * W := by
  unfold score
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp (he ha)
  exact (column sx sa ca l f).trans w

theorem energy (X : Finset α) (E : Finset (Finset α)) (l : ℕ) (f : ℕ → ℤ) :
    ∑ a ∈ E, ∑ b ∈ E, kernel X a b l (product f) =
      ∑ u ∈ X.powersetCard l, (score f E u)^2 := by
  rw [exchange]
  refine sum_congr rfl fun u _ => ?_
  simp only [score,sq,product,sum_mul,mul_sum]
  exact sum_comm

/-- Every entry of a Gram factorization is indexed by a single overlap. -/
structure Certificate (m k l : ℕ) (f : ℕ → ℤ) (W G d : ℤ) (vs : Factors) : Prop where
  scale : 0 < d
  weight : single m k l f = W
  entry : ∀ t : Fin (k+1), joint m k k t (gram vs) =
    d * (((m.choose k : ℤ)*W^2-G) + (if t.val=k then (m.choose k : ℤ)*G else 0)
      - (m.choose k : ℤ)*(m.choose l : ℤ)*joint m k l t (product f))

variable {vs : Factors}

theorem pointwise (cert : Certificate m k l f W G d vs) (sx : X.card = m)
    {a b : Finset α} (ha : a ∈ X.powersetCard k) (hb : b ∈ X.powersetCard k) :
    kernel X a b k (gram vs) =
      d * (((m.choose k : ℤ)*W^2-G) + (if b=a then (m.choose k : ℤ)*G else 0)
          - (m.choose k : ℤ)*(m.choose l : ℤ)*kernel X a b l (product f)) := by
  obtain ⟨sa,ca⟩ := mem_powersetCard.mp ha
  obtain ⟨sb,cb⟩ := mem_powersetCard.mp hb
  have le : (a ∩ b).card ≤ k := (card_le_card inter_subset_left).trans ca.le
  have eq : (a ∩ b).card = k ↔ b = a := by
    refine ⟨fun h => ?_,by rintro rfl; simpa using ca⟩
    exact (eq_of_subset_of_card_le inter_subset_right (cb.trans h.symm).le).symm.trans
      (eq_of_subset_of_card_le inter_subset_left (ca.trans h.symm).le)
  rw [two_columns sx sa ca sb cb,two_columns sx sa ca sb cb]
  simpa only [eq] using cert.entry ⟨_,Nat.lt_succ_of_le le⟩

theorem sum_diagonal (S : Finset α) (a : ℤ) :
    ∑ x ∈ S, ∑ y ∈ S, (if y=x then a else 0) = S.card * a := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro x hx
  simp [hx]

theorem norm_bound (cert : Certificate m k l f W G d vs) (sx : X.card = m)
    (he : E ⊆ X.powersetCard k) :
    (m.choose k : ℤ)*((m.choose l : ℤ)*(∑ u ∈ X.powersetCard l, (score f E u)^2) -
      (E.card*W)^2) ≤ G*E.card*((m.choose k : ℤ)-E.card) := by
  have pos : 0 ≤ ∑ a ∈ E, ∑ b ∈ E, kernel X a b k (gram vs) := by
    rw [exchange]
    exact sum_nonneg fun u _ => positive vs E u
  have v := le_trans pos (sum_le_sum (s:=E) (fun a ha =>
    sum_le_sum (s:=E) (fun b hb => (pointwise cert sx (he ha) (he hb)).le)))
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib] at v
  rw [sum_diagonal,energy] at v
  simp only [sum_const,nsmul_eq_mul] at v
  have h := nonneg_of_mul_nonneg_right v cert.scale
  linarith only [h]

end Erdos1020.Slice
#print axioms Erdos1020.Slice.norm_bound
