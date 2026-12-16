import DoubleMark

/-!
For a collection of m marked points use the two-mark estimate on every
unordered pair. The unmarked list is shared, so the resulting loss is at
least the smaller of 3A and A + mB, with A and B the two binomial weights.
-/
namespace Erdos1020.Exterior
open Finset Four Four.Next
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n t k : ℕ} {K J : Edge n} {F : Family n}

/-- Sum over all pairs without assuming that any two lists have equal size. -/
theorem sum_pairs {α : Type} [DecidableEq α] (s : Finset α) (w : α → ℕ)
    (a b : ℕ) (hs : 2 ≤ s.card)
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → a ≤ b + w x + w y) :
    s.card * a ≤ s.card * b + 2 * ∑ x ∈ s, w x := by
  let m := s.card - 1
  have each (x) (hx : x ∈ s) :
      m*a + w x ≤ m*b + m*w x + ∑ y ∈ s, w y := by
    have e := sum_le_sum (s:=s.erase x) (fun y hy =>
      h x hx y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm)
    rw [sum_add_distrib,sum_const,sum_const,card_erase_of_mem hx,smul_eq_mul,smul_eq_mul,
      Nat.mul_add] at e
    have f := sum_erase_add s w hx
    unfold m
    omega
  have all := sum_le_sum (s:=s) each
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,← mul_sum] at all
  have me : s.card = m+1 := by unfold m; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < m by unfold m; omega)
  linarith only [all,congrArg (fun z => z * ∑ y ∈ s, w y) me]

theorem combine_marks {m A B h u : ℕ} (a : 0 < A) (lo : A ≤ h)
    (p : m * (3*A*B) ≤ m * (B*h) + 2*(A*u)) :
    min (3*A) (A+m*B) ≤ h+u := by
  by_cases high : 3*A ≤ h
  · omega
  apply Nat.le_of_mul_le_mul_left _ a
  by_cases c : m*B ≤ 2*A
  · rw [min_eq_right (by omega)]
    have q := Nat.mul_le_mul_right (h-A) c
    rw [Nat.mul_sub,Nat.mul_sub] at q
    have d := Nat.mul_le_mul_left (m*B) lo
    have e := Nat.mul_le_mul_left (2*A) lo
    have z : m*B*h + 2*A*A ≤ 2*A*h + m*B*A := by omega
    linarith only [p,z]
  · rw [min_eq_left (by omega)]
    have q := Nat.mul_le_mul_right (3*A-h) (Nat.le_of_not_ge c)
    rw [Nat.mul_sub,Nat.mul_sub] at q
    have d := Nat.mul_le_mul_left (m*B) (Nat.le_of_not_ge high)
    have e := Nat.mul_le_mul_left (2*A) (Nat.le_of_not_ge high)
    have z : 2*A*(3*A) + m*B*h ≤ m*B*(3*A) + 2*A*h := by omega
    linarith only [p,z]

def markLoss (t k m : ℕ) := min (3*t.choose (k+1)) (t.choose (k+1) + m*t.choose k)

theorem marked_holes (d : Chart K t) (cap : 3*(k+1) ≤ t) (inc : J ⊆ K) (size : 2 ≤ J.card)
    (blocks : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → Blocks F ((K.erase x).erase y)) :
    markLoss t k J.card ≤ (meetFamily (segment n 3) (k+2) \ F).card := by
  let U := d.group F ∅ (k+1)
  let V (x) := d.group F {x} k
  let A := t.choose (k+1)
  let B := t.choose k
  have weighted : J.card * (3*A*B) ≤ J.card * (B*U.card) +
      2 * ∑ x ∈ J, A * (V x).card := by
    apply sum_pairs J (fun x => A * (V x).card) _ _ size
    intro x hx y hy ne
    have bl := blocks x hx y hy ne
    have h := two_marks d cap ((erase_subset y _).trans (erase_subset x K)) bl (inc hx) (inc hy)
      (fun z => notMem_erase x K (mem_of_mem_erase z)) (notMem_erase _ _) ne
    rw [Nat.mul_add,← Nat.add_assoc] at h
    exact h
  rw [← mul_sum] at weighted
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
  have h := d.regular cap ((erase_subset y _).trans (erase_subset x K)) (blocks x hx y hy ne)
  have p : (∅ : Edge n) ⊆ K := empty_subset _
  rw [← d.gcard p] at h
  have lo : markLoss t k J.card ≤ U.card + ∑ x ∈ J, (V x).card :=
    combine_marks (Nat.choose_pos (by omega)) h weighted
  have q (z) (hz : z ∈ J) : ({z} : Edge n) ⊆ K := singleton_subset_iff.mpr (inc hz)
  have pair : (J : Set (Fin n)).PairwiseDisjoint V := by
    intro i hi j hj neq
    exact d.gsep (q i hi) (q j hj) (by simpa using neq) F k k
  have sep : Disjoint U (J.biUnion V) := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hb
    exact disjoint_left.mp (d.gsep p (q i hi) (by simp) F (k+1) k) ha h
  have sub : U ∪ J.biUnion V ⊆ meetFamily (segment n 3) (k+2) \ F := by
    apply union_subset (d.gsub p F (by simp))
    intro a ha
    obtain ⟨z,hz,m⟩ := mem_biUnion.mp ha
    exact d.gsub (q z hz) F (by rw [card_singleton]; omega) m
  have cmp := card_le_card sub
  rw [card_union_of_disjoint sep,card_biUnion pair] at cmp
  exact lo.trans cmp

theorem chart_exists (dis : Disjoint K (segment n 3)) (sz : K.card + 3 + t = n) :
    Nonempty (Chart K t) := by
  have hn : 3 ≤ n := by omega
  let T := (univ : Edge n) \ (K ∪ segment n 3)
  have size : T.card = t := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),
      card_union_of_disjoint dis,segment_count hn,card_univ,Fintype.card_fin]
    omega
  let e := (equivFinOfCardEq size).symm
  let c (i : Fin 3) : Fin n := ⟨i.val,i.isLt.trans_le hn⟩
  exact ⟨{
    c := ⟨c,fun _ _ h0 => Fin.ext (congrArg (fun x : Fin n => x.val) h0)⟩
    f := ⟨fun i => (e i).val,fun _ _ h0 => e.injective (Subtype.ext h0)⟩
    cm := fun i => segment_mem.mpr i.isLt
    dis := dis
    out := fun i => (mem_sdiff.mp (e i).property).2 }⟩

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.marked_holes
