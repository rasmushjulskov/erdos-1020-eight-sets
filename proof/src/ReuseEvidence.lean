import ReuseData
import Chunks

/-! If two slots have the same supplied histogram and satisfy the same
cap requirement, use one actual recipe twice. The original weights and
premiums remain attached to their own rows. No equality of the two
physical map algorithms is required. -/
namespace EMC.U.Projection.Concrete.Reuse
open Pricing
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

theorem six_safe {i : Nat} (hi : i < 769) :
    select i ∈ keep ∧ select i < 769 ∧ histogram (select i) = histogram i ∧
    (sixAt (select i)).cap = (sixAt i).cap := by
  have lt : i < 1012 := by omega
  have a := List.all_eq_true.mp selected _ (List.mem_range.mpr lt)
  simp only [valid,ite_eq_left hi,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at a
  rcases a with e|⟨⟨e,z⟩,l,c⟩
  · rw [e]
    exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr lt,beq_iff_eq.mpr e⟩,hi,rfl,rfl⟩
  · exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),beq_iff_eq.mpr e⟩,l,z,c⟩

theorem seven_safe {i : Nat} (lo : 769 ≤ i) (hi : i < 1012) :
    select i ∈ keep ∧ 769 ≤ select i ∧ select i < 1012 ∧ histogram (select i) = histogram i := by
  have a := List.all_eq_true.mp selected _ (List.mem_range.mpr hi)
  simp only [valid,ite_eq_right (Nat.not_lt.mpr lo),Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq] at a
  rcases a with e|⟨⟨e,z⟩,l,r⟩
  · rw [e]
    exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hi,beq_iff_eq.mpr e⟩,lo,hi,rfl⟩
  · exact ⟨List.mem_filter.mpr ⟨List.mem_range.mpr r,beq_iff_eq.mpr e⟩,l,r,z⟩

def redirect (x : Entry) : Entry := ⟨select x.id,x.a,x.kind⟩
def Passed := ∀ i ∈ keep, matchesMap i = true

theorem Passed.six (pass : Passed) {i : Nat} (hi : i < 769) :
    encode keys (frequencies 6 (sixAt (select i))) = (histogram i : Int) := by
  obtain ⟨a,b,c,_⟩ := six_safe hi
  have w := eq_of_beq (pass _ a)
  rw [← evaluate_eq (six_valid _),← c]
  simpa only [ite_eq_left b] using w

theorem Passed.seven (pass : Passed) {i : Nat} (lo : 769 ≤ i) (hi : i < 1012) :
    encode keys (frequencies 7 (sevenAt (select i))) = (histogram i : Int) := by
  obtain ⟨a,b,_,c⟩ := seven_safe lo hi
  have w := eq_of_beq (pass _ a)
  rw [← evaluate_eq (seven_valid _),← c]
  simpa only [ite_eq_right (Nat.not_lt.mpr b)] using w

theorem redirected {x : Entry} (h : correctRow x = true) : correctRow (redirect x) = true := by
  rcases x with ⟨i,a,k⟩
  cases k <;> simp only [correctRow,connected,redirect,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq] at h ⊢
  · have s := seven_safe h.1.1 h.1.2
    exact ⟨decide_eq_true ⟨s.2.1,s.2.2.1⟩,h.2⟩
  · exact ⟨decide_eq_true (six_safe h.1).2.1,h.2⟩
  · have s := six_safe h.1.1
    exact ⟨⟨decide_eq_true s.2.1,s.2.2.2.trans h.1.2⟩,h.2⟩
  · have s := six_safe h.1.1
    exact ⟨⟨decide_eq_true s.2.1,s.2.2.2.trans h.1.2⟩,⟨h.2.1,decide_eq_true h.2.2⟩⟩

theorem row (pass : Passed) {x : Entry} (h : correctRow x = true) :
    encode keys (hits (redirect x)) = word x := by
  rcases x with ⟨i,a,k⟩
  cases k with
  | seven =>
    simp only [correctRow,connected,Bool.and_eq_true,decide_eq_true_eq] at h
    change encode keys (fun k => (a:Int)*frequencies 7 (sevenAt (select i)) k) =
      (a:Int)*(histogram i : Int) + 0
    rw [encode_mul,pass.seven h.1.1 h.1.2,Int.add_zero]
  | six | anchor _ =>
    simp only [correctRow,connected,Bool.and_eq_true,decide_eq_true_eq] at h
    have le : i < 769 := by first | exact h.1 | exact h.1.1
    change encode keys (fun k => (a:Int)*frequencies 6 (sixAt (select i)) k) =
      (a:Int)*(histogram i : Int) + 0
    rw [encode_mul,pass.six le,Int.add_zero]
  | quoteAt j =>
    simp only [correctRow,connected,Bool.and_eq_true,decide_eq_true_eq] at h
    change encode keys (fun k => (a:Int)*frequencies 6 (sixAt (select i)) k +
      delta (atQuote j).key (surcharge a j) k) =
      (a:Int)*(histogram i : Int) + place (address j) * surcharge a j
    rw [encode_add,encode_mul,pass.six h.1.1,single_price h.2.1]

theorem bound {xs : List Entry} (h : ∀ x ∈ xs, correctRow x = true) (k : Nat) :
    0 ≤ Z xs (fun x => hits (redirect x) k) ∧ Z xs (fun x => hits (redirect x) k) ≤ Z xs limit := by
  induction xs with
  | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons x xs ih =>
    have a := digit_bound (redirected (h x (by simp))) k
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Z,Z]
    have eq : limit (redirect x) = limit x := rfl
    omega

variable {C : Cert} {xs : List Entry} {t j : Int} {ub : Nat}
def shared (b : Book C) : Book C := ⟨fun i => b.seven (select i),fun i => b.six (select i)⟩

theorem shared_caps (b : Book C) (x : Entry) :
    caps (shared b) x.id x.kind = caps b (redirect x).id (redirect x).kind := by
  rcases x with ⟨i,a,k⟩
  cases k <;> simp only [caps,shared,redirect]

theorem shared_contribution (b : Book C) (x : Entry) (c : Nat) :
    contribution (shared b) x c = contribution b (redirect x) c := by
  rcases x with ⟨i,a,k⟩
  cases k <;> simp only [contribution,shared,redirect]

theorem reused (ok : Checked C t j ub) (hc : Correct C) (pass : Passed)
    {cs ds : List (Nat × Nat)}
    (col : Columns C.columns P1High.cert.columns cs) (rows : Rows xs ds)
    (size : Z ds (fun d => d.1) < radix)
    (agree : combinePages cs = Z ds (fun d => d.2)) : Coefficients C xs := by
  obtain ⟨order,width,packed⟩ := col.details
  obtain ⟨all,lo,hi⟩ := rows.details
  rw [List.all_eq_true] at all
  refine ⟨shared (book ok hc),?_,?_⟩
  · intro x hx
    have e := caps_proved ok hc (x:=redirect x) ((Bool.and_eq_true _ _).mp (redirected (all x hx))).1
    rw [shared_caps]
    exact e
  · have same : C.columns.flatten.map key = keys := by rw [List.map_flatten,order,keys,keyPages]
    have right := z_equal xs (f:=fun x => encode keys (hits (redirect x))) (g:=word)
      (fun x hx => row pass (all x hx))
    have pack := packed.trans (agree.trans hi.symm)
    rw [pages_eq,← right,← encode_sum (f:=fun x => hits (redirect x)),← same,encode_map] at pack
    have eq := recover C.columns.flatten (f:=goal) (g:=fun c => Z xs (fun x => hits (redirect x) (key c))) (by
      intro c hc'
      obtain ⟨p,hp,mem⟩ := List.mem_flatten.mp hc'
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp width p hp) c mem))
      (by
        intro c _
        have a := bound all (key c)
        exact ⟨a.1,Int.lt_of_le_of_lt a.2 (by rw [lo]; exact size)⟩) pack
    intro c hx
    apply (eq c hx).trans
    apply z_equal
    intro x _
    have a := (hit_count ok hc (redirect x) c).symm
    rw [shared_contribution]
    exact a

end EMC.U.Projection.Concrete.Reuse
#print axioms EMC.U.Projection.Concrete.Reuse.reused
