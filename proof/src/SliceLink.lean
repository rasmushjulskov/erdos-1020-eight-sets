import SliceHoles
import SliceCross36
import SliceCross37

/-! The exterior members of a deletion block triples in the link.
Here the two families differ and there is no sign exception. -/
namespace Erdos1020.Slice
open Finset Four Four.Next Erdos1020Proof Exterior
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

structure Forced (N M L W G a z : ℤ) : Prop where
  n : 0 < N
  m : 0 < M
  w : 0 ≤ W
  g : 0 ≤ G
  scale : 0 < a
  size : a ≤ N
  low : 0 ≤ z
  cap : 2*z ≤ 3*M
  sign : 0 ≤ M*L-z*W
  gap : z*(3*M-z)*G*(N-a) < a*N*(M*L-z*W)^2

variable {N M L W G a z e h t : ℤ}

theorem force (ok : Forced N M L W G a z)
    (lo : a ≤ e) (en : e ≤ N) (loss : e*L ≤ t)
    (variance : N*(M*t-h*(e*W))^2 ≤ h*(3*M-h)*(G*e*(N-e))) :
    z < h := by
  by_contra! le
  have ep := ok.scale.trans_le lo
  have pos := mul_nonneg ep.le ok.sign
  have low : e*(M*L-z*W) ≤ M*t-h*(e*W) := by
    have q := mul_le_mul_of_nonneg_left loss ok.m.le
    have t' := mul_le_mul_of_nonneg_right le (mul_nonneg ep.le ok.w)
    linarith only [q,t']
  have hi : h*(3*M-h) ≤ z*(3*M-z) := by
    have b : 0 ≤ 3*M-z-h := by linarith only [le,ok.cap]
    linarith only [mul_nonneg (sub_nonneg.mpr le) b]
  have q := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos low 2) ok.n.le).trans
    (variance.trans (mul_le_mul_of_nonneg_right hi
      (mul_nonneg (mul_nonneg ok.g ep.le) (sub_nonneg.mpr en))))
  have x : 0 ≤ 3*M-z := by linarith only [ok.m,ok.cap]
  have upper := mul_le_mul_of_nonneg_left (sub_le_sub_left lo N)
    (mul_nonneg (mul_nonneg ok.low x) (mul_nonneg ok.g ep.le))
  have lower := mul_le_mul_of_nonneg_right lo
    (mul_nonneg (mul_nonneg ok.n.le ep.le) (sq_nonneg (M*L-z*W)))
  have contra := mul_lt_mul_of_pos_left ok.gap ep
  linarith only [q,upper,lower,contra]

variable {n l k : ℕ} {F D : Family n} {f : ℕ → ℤ}
  {d : ℤ} {vs : Factors}

theorem cross_lower (game : Game D (k+1)) (bound : ∀ A ∈ D, Blocks F A)
    (cap : 3*l + (k+1) + 3 ≤ n)
    (sign : ∀ i : Fin (l+1), 0 ≤ f i) {A : Edge n} (ha : A ∈ outs D) :
    (((n-3-(k+1)).choose l : ℕ) : ℤ) * f 0 ≤ ∑ p ∈ holes F l, f (p.2 ∩ A).card := by
  obtain ⟨ma,oa⟩ := mem_filter.mp ha
  have ca := game.uniform _ ma
  have lower := disjoint_count (l:=l) (by omega) (outside_avoids _ oa)
    (by omega) (bound _ ma)
  rw [ca] at lower
  have pos : 0 ≤ f 0 := sign 0
  refine (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr lower) pos).trans ?_
  rw [← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_le_sum
  intro p hp
  split
  · next dis => rw [disjoint_iff_inter_eq_empty.mp dis,card_empty]
  · have h := (card_le_card (inter_subset_left (s₁:=p.2) (s₂:=A))).trans_eq
      (hole_info hp).2.2.1
    exact sign ⟨_,Nat.lt_succ_of_le h⟩

theorem cross (game : Game D (k+1)) (bound : ∀ A ∈ D, Blocks F A)
    (cap : 3*l + (k+1) + 3 ≤ n) (lo : a ≤ (outs D).card)
    (cert : Certificate (n-3) (k+1) l f W G d vs)
    (sign : ∀ i : Fin (l+1), 0 ≤ f i)
    (ok : Forced ((n-3).choose (k+1)) ((n-3).choose l)
      ((((n-3-(k+1)).choose l : ℕ) : ℤ) * f 0) W G a z) :
    z < (holes F l).card := by
  have sz : 3 ≤ n := by omega
  have sum : ((outs D).card : ℤ)*((((n-3-(k+1)).choose l : ℕ) : ℤ) * f 0) ≤
      ∑ p ∈ holes F l, score f (outs D) p.2 := by
    rw [← nsmul_eq_mul,← sum_const]
    unfold score
    rw [sum_comm (s:=holes F l)]
    exact sum_le_sum (fun _ m => cross_lower game bound cap sign m)
  have size := card_le_card (outside game)
  rw [card_powersetCard,pool_card sz] at size
  exact force ok lo (by exact_mod_cast size) sum
    (mixed (H:=holes F l) cert (pool_card sz) (outside game)
      (segment_count sz) (filter_subset _ _))

theorem cross36 {F : Family 37} (game : Game F 9) (lo : 6871598 ≤ (outs (part F false)).card) :
    2044494 ≤ (holes (part F true) 7).card := by
  have h := cross (l:=7) (a:=6871598) (z:=2044493)
    (drop_game (k:=6) game (by decide)) (F:=part F true)
    (fun _ m => game.blocks_link (n:=36) (by decide) m)
    (by decide) (by omega) Cross36.gram_cert Cross36.sign (by constructor <;> decide +kernel)
  omega

theorem cross37 {F : Family 38} (game : Game F 9) (lo : 9414269 ≤ (outs (part F false)).card) :
    2663785 ≤ (holes (part F true) 7).card := by
  have h := cross (l:=7) (a:=9414269) (z:=2663784)
    (drop_game (k:=6) game (by decide)) (F:=part F true)
    (fun _ m => game.blocks_link (n:=37) (by decide) m)
    (by decide) (by omega) Cross37.gram_cert Cross37.sign (by constructor <;> decide +kernel)
  omega

end Erdos1020.Slice
#print axioms Erdos1020.Slice.cross36
#print axioms Erdos1020.Slice.cross37
