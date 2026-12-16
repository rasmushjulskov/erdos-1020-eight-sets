import Dual
namespace EMC.U
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

variable {α : Type}

theorem zAppend (xs ys : List α) (f : α → Int) :
    Z (xs ++ ys) f = Z xs f + Z ys f := by
  induction xs with
  | nil => simp [Z]
  | cons x xs ih => simp only [List.cons_append,Z,ih,Int.add_assoc]

theorem zAdd (xs : List α) (f g : α → Int) :
    Z xs (fun x => f x + g x) = Z xs f + Z xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Z, Z, Z, ih]; omega

theorem zMul (xs : List α) (k : Int) (f : α → Int) :
    Z xs (fun x => k * f x) = k * Z xs f := by
  induction xs with
  | nil => simp [Z]
  | cons x xs ih => rw [Z, Z, ih, Int.mul_add]

theorem zMono (xs : List α) {f g : α → Int} (h : ∀ x ∈ xs, f x ≤ g x) :
    Z xs f ≤ Z xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [Z,Z]
    exact Int.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem zNat (xs : List α) (f : α → Nat) :
    Z xs (fun x => (f x : Int)) = ((xs.map f).sum : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Z, ih]

def Ordered (xs : List Nat) (a b : Nat) : Prop :=
  a ≤ b ∧ (∀ c ∈ xs, a < key c ∧ key c ≤ b ∧ valid c = true) ∧
  xs.Pairwise (fun c d => key c < key d)

theorem sortedSpec {xs a b} (h : sorted xs a b = true) : Ordered xs a b := by
  induction xs generalizing a with
  | nil =>
    simp only [sorted, beq_iff_eq] at h
    simp [Ordered,h]
  | cons c cs ih =>
    simp only [sorted,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨lt,hc⟩,rest⟩ := h
    obtain ⟨le,range,pw⟩ := ih rest
    refine ⟨by omega,?_,List.pairwise_cons.mpr ⟨fun d hd => (range d hd).1,pw⟩⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | m
    · exact ⟨lt,le,hc⟩
    · exact ⟨Nat.lt_trans lt (range d m).1,(range d m).2⟩

theorem Ordered.join {xs ys a b c} (h : Ordered xs a b) (k : Ordered ys b c) :
    Ordered (xs ++ ys) a c := by
  refine ⟨Nat.le_trans h.1 k.1,?_,List.pairwise_append.mpr ⟨h.2.2,k.2.2,?_⟩⟩
  · intro x hx
    rcases List.mem_append.mp hx with l | r
    · obtain ⟨lo,hi,hv⟩ := h.2.1 x l
      exact ⟨lo,Nat.le_trans hi k.1,hv⟩
    · exact ⟨Nat.lt_of_le_of_lt h.1 (k.2.1 x r).1,(k.2.1 x r).2⟩
  · intro x hx y hy
    exact Nat.lt_of_le_of_lt (h.2.1 x hx).2.1 (k.2.1 y hy).1

theorem Parts.spec {xss a b n w j} (h : Parts xss a b n w j) :
    Ordered xss.flatten a b ∧ xss.flatten.length = n ∧
    Z xss.flatten (fun c => wt c) = w ∧ Z xss.flatten adj = j := by
  induction h with
  | nil => simp [Ordered,Z]
  | cons h _ ih =>
    simp only [test,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨h,hc⟩,hw⟩,hj⟩ := h
    obtain ⟨o,n,w,j⟩ := ih
    rw [List.flatten_cons,List.length_append,zAppend,zAppend,hc,hw,hj,n,w,j]
    exact ⟨(sortedSpec h).join o,rfl,rfl,rfl⟩

theorem validWeight {c} (hv : valid c = true) :
    0 < (wt c : Int) ∧ H / (wt c : Int) * wt c = H := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨hp,_⟩,_⟩,hd⟩,_⟩ := hv
  have div : wt c ∣ 2654208 := ⟨2654208 / wt c, by rw [Nat.mul_comm,hd]⟩
  exact ⟨by omega,Int.ediv_mul_cancel (Int.ofNat_dvd.mpr div)⟩

theorem point {m : Nat → Nat} {c : Nat} (hv : valid c = true)
    (box : lo c ≤ m (key c) ∧ m (key c) ≤ hi c) :
    coeff c * y m c + H * adj c ≤ H * (D * (m (key c) : Int)) := by
  obtain ⟨hp,hd⟩ := validWeight hv
  have he : residual c * (endpoint c : Int) ≤ residual c * (m (key c) : Int) := by
    unfold endpoint
    split
    · apply Int.mul_le_mul_of_nonneg_left <;> omega
    · apply Int.mul_le_mul_of_nonpos_left <;> omega
  have ha : adj c * (wt c : Int) ≤ residual c * (m (key c) : Int) :=
    Int.le_trans (Int.ediv_mul_le _ (by omega)) he
  have hn : 0 ≤ H / (wt c : Int) := Int.ediv_nonneg (by decide +kernel) (by omega)
  have hl := Int.mul_le_mul_of_nonneg_left ha hn
  rw [Int.mul_comm (adj c),← Int.mul_assoc,hd,Int.mul_left_comm _ (residual c)] at hl
  change H * adj c ≤ residual c * y m c at hl
  have heq : (wt c : Int) * y m c = H * m (key c) := by
    rw [y, ← Int.mul_assoc, Int.mul_comm (wt c : Int), hd]
  rw [residual, Int.sub_mul, Int.mul_assoc, heq, Int.mul_left_comm D] at hl
  rw [Int.add_comm]
  exact (show ∀ x y z : Int, x ≤ y-z → x+z ≤ y from by intros; omega) _ _ _ hl

theorem Rows.sum {r : Cert} {m : Nat → Nat} (h : Rows r m) :
    H * T r ≤ Z r.columns.flatten (fun c => coeff c * y m c) := by
  simp only [T,coeff,Int.add_mul,Int.mul_add,zAdd]
  exact Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add
    (Int.add_le_add h.order h.deadline) h.fixed) h.lift) h.variance) h.branch

theorem sound {r : Cert} {t j : Int} {ub : Nat} {m : Nat → Nat}
    (ok : Checked r t j ub) (box : Box r m) (rows : Rows r m) :
    13884156 ≤ ub + mass r m := by
  obtain ⟨b,hb⟩ := ok.parts
  obtain ⟨ordered,_,_,hj⟩ := hb.spec
  have h := zMono r.columns.flatten
    (f := fun c => coeff c * y m c + H * adj c)
    (g := fun c => H * (D * (m (key c) : Int)))
    (fun c hc => point (ordered.2.1 c hc).2.2 (box c hc))
  rw [zAdd,zMul,hj,zMul,zMul,zNat] at h
  have l := rows.sum
  rw [ok.rhs] at l
  have k : H * (t + j) ≤ H * (D * (mass r m : Int)) := by
    rw [Int.mul_add]
    exact Int.le_trans (Int.add_le_add l (Int.le_refl _)) (by
      exact h)
  have lower := Int.le_of_mul_le_mul_left k (by decide +kernel)
  have strict := ok.round
  unfold D at lower strict
  omega
end EMC.U
#print axioms EMC.U.sound
#check EMC.U.sound
