import Checks

/-! Give each recipe a single, unweighted histogram. All repeated uses
of it, weights, premium terms, rounding and comparisons against the six
coefficient streams are discharged separately. -/
namespace EMC.U.Projection.Concrete
open Sampling Pricing
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def frequencies (r : Nat) {n : Nat} (f : Frame n) (k : Nat) : Int := multiplicity r f k
structure Histograms : Prop where
  six : ∀ i, i < 769 → encode keys (frequencies 6 (sixAt i)) = histogram i
  seven : ∀ i, 769 ≤ i → i < 1012 → encode keys (frequencies 7 (sevenAt i)) = histogram i

theorem single_price {i : Nat} (h : located i = true) (v : Int) :
    encode keys (delta (atQuote i).key v) = place (address i) * v := by
  rw [located,beq_iff_eq,lookup_eq] at h
  exact single_digit distinct_keys h v

theorem encoded_row (hist : Histograms) {x : Entry} (h : correctRow x = true) :
    encode keys (hits x) = word x := by
  rcases x with ⟨i,a,k⟩
  cases k with
  | seven =>
    simp only [correctRow,connected,Bool.and_eq_true,decide_eq_true_eq] at h
    change encode keys (fun k => (a:Int)*frequencies 7 (sevenAt i) k) =
      (a:Int)*(histogram i : Int) + 0
    rw [encode_mul,hist.seven i h.1.1 h.1.2,Int.add_zero]
  | six | anchor _ =>
    simp only [correctRow,connected,Bool.and_eq_true,decide_eq_true_eq] at h
    have le : i < 769 := by first | exact h.1 | exact h.1.1
    change encode keys (fun k => (a:Int)*frequencies 6 (sixAt i) k) =
      (a:Int)*(histogram i : Int) + 0
    rw [encode_mul,hist.six i le,Int.add_zero]
  | quoteAt j =>
    simp only [correctRow,connected,Bool.and_eq_true,decide_eq_true_eq] at h
    change encode keys (fun k => (a:Int)*frequencies 6 (sixAt i) k +
      delta (atQuote j).key (surcharge a j) k) =
      (a:Int)*(histogram i : Int) + place (address j) * surcharge a j
    rw [encode_add,encode_mul,hist.six i h.1.1,single_price h.2.1]

theorem layer_bound {n r : Nat} (size : (ground n r).length ≤ 1560780)
    (a : Nat) (f : Frame n) (k : Nat) :
    0 ≤ (a:Int)*multiplicity r f k ∧ (a:Int)*multiplicity r f k ≤ (a:Int)*1560780 := by
  have up : multiplicity r f k ≤ 1560780 := Nat.le_trans (List.length_filter_le _ _) size
  exact ⟨Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _),
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr up) (Int.natCast_nonneg _)⟩

theorem digit_bound {x : Entry} (h : correctRow x = true) (k : Nat) :
    0 ≤ hits x k ∧ hits x k ≤ limit x := by
  have a : (ground 25 6).length ≤ 1560780 := by
    rw [ground,picks_length,List.length_finRange]; decide +kernel
  have b : (ground 29 7).length ≤ 1560780 := by
    rw [ground,picks_length,List.length_finRange]; decide +kernel
  rcases x with ⟨i,w,v⟩
  cases v with
  | seven => simpa only [hits,limit,extra,Int.add_zero] using layer_bound b w (sevenAt i) k
  | six | anchor _ => simpa only [hits,limit,extra,Int.add_zero] using layer_bound a w (sixAt i) k
  | quoteAt j =>
    simp only [correctRow,Bool.and_eq_true,decide_eq_true_eq] at h
    have p := h.2.2
    have z := layer_bound a w (sixAt i) k
    simp only [hits,limit,extra]
    split <;> omega

theorem bounded_sum {xs : List Entry} (h : ∀ x ∈ xs, correctRow x = true) (k : Nat) :
    0 ≤ Z xs (fun x => hits x k) ∧ Z xs (fun x => hits x k) ≤ Z xs limit := by
  induction xs with
  | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons x xs ih =>
    have a := digit_bound (h x (by simp)) k
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Z,Z]
    omega

theorem proved {C : Cert} {xs : List Entry} (hist : Histograms)
    (good : goodWords xs = true) (order : consistent C.columns = true)
    (width : validWidths C.columns = true) (eq : byPages C.columns goal = Z xs word) :
    Exact C xs := by
  rw [goodWords,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
  rw [consistent,beq_iff_eq] at order
  have same : C.columns.flatten.map key = keys := by rw [List.map_flatten,order,keys]
  have right := z_equal xs (f:=fun x => encode keys (hits x)) (g:=word)
    (fun x hx => encoded_row hist (good.1 x hx))
  rw [pages_eq,← right,← encode_sum,← same,encode_map] at eq
  apply recover _ _ _ eq
  · intro c hc
    obtain ⟨p,hp,mem⟩ := List.mem_flatten.mp hc
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp width p hp) c mem)
  · intro c _
    have a := bounded_sum good.1 (key c)
    exact ⟨a.1,Int.lt_of_le_of_lt a.2 good.2⟩
end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.proved
