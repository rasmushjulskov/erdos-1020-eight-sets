import Limits
namespace EMC.U
open Deadline Sampling
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

/-- Labels in the source files are one-based. EMC.Point is zero-based. -/
def P : Edge := [6,10,11,15,19,20,22,26]
def Q : Edge := [6,8,9,12,15,18,22,29]
def X : Edge := [4,7,8,11,15,19,23,27]
theorem present_edges : P ∈ allEdges ∧ Q ∈ allEdges ∧ X ∈ allEdges := by
  rw [allEdges,mem_picks,mem_picks,mem_picks]; decide +kernel

def later (ref : Edge) : Test := fun z n => decide (n ≤ cnt (z.val+1) ref)
def before (ref : Edge) : Test := fun z n => decide (cnt (z.val+1) ref ≤ n)
def against (ref : Edge) (m : Nat) : Test := fun z n =>
  decide (m * cnt (z.val+1) ref + (4-m) * n ≤ cnt (z.val+1) points)

theorem at_point {e : Edge} {p : Test} (h : testOn p e = true) (z : Point) :
    p z (cnt (z.val+1) e) = true := by
  have := List.all_eq_true.mp h z (show z ∈ points by simp [points])
  simpa only [Nat.zero_add] using this

theorem to_earlier {a b : Edge} (same : a.length = b.length)
    (sa : a.Pairwise fun i j => i.val < j.val)
    (sb : b.Pairwise fun i j => i.val < j.val)
    (h : ∀ z : Point, cnt (z.val+1) b ≤ cnt (z.val+1) a) : Earlier a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [Earlier] at same ⊢
  | cons x a ih =>
    cases b with
    | nil => simp at same
    | cons y b =>
      obtain ⟨px,oa⟩ := List.pairwise_cons.mp sa
      obtain ⟨py,ob⟩ := List.pairwise_cons.mp sb
      have le : x.val ≤ y.val := by
        have hy := h y
        have yes : first (y.val+1) y = true := decide_eq_true (Nat.lt_succ_self _)
        simp only [cnt,List.filter_cons,yes,↓reduceIte,List.length_cons] at hy
        by_cases k : first (y.val+1) x = true
        · have hv : x.val < y.val + 1 := of_decide_eq_true k; omega
        · have ge : y.val+1 ≤ x.val := by simp [first] at k; omega
          have nil : a.filter (first (y.val+1)) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro z hz H
            have := px z hz
            have hv : z.val < y.val + 1 := of_decide_eq_true H
            omega
          simp [k,nil] at hy
      refine ⟨le,ih (by simpa using same) oa ob ?_⟩
      intro z
      by_cases k : y.val < z.val + 1
      · have hy := h z
        have d : first (z.val+1) y = true := decide_eq_true k
        have e : first (z.val+1) x = true := decide_eq_true (by omega : x.val < z.val+1)
        simp only [cnt,List.filter_cons,e,d,↓reduceIte,List.length_cons] at hy
        exact Nat.le_of_succ_le_succ hy
      · have nil : b.filter (first (z.val+1)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro w hw H
          have := py w hw
          have hv : w.val < z.val+1 := of_decide_eq_true H
          omega
        rw [cnt,nil]; exact Nat.zero_le _

theorem forced_missing {F : Family} (sh : Shifted F) {ref : Edge}
    (hr : ref ∈ allEdges) (neg : F ref = false) {e : Edge} (he : e ∈ allEdges)
    (h : testOn (later ref) e = true) : F e = false := by
  cases m : F e with
  | false => rfl
  | true =>
    have earl := to_earlier ((Witness.length_free hr).trans (Witness.length_free he).symm)
      (Move.sorted_edge hr) (Move.sorted_edge he)
      (fun z => of_decide_eq_true (at_point h z))
    have := sh _ _ hr ⟨he,m⟩ earl
    exact False.elim (by simp [neg] at this)

theorem forced_present {F : Family} (sh : Shifted F) {ref : Edge}
    (hr : Member F ref) {e : Edge} (he : e ∈ allEdges)
    (h : testOn (before ref) e = true) : F e = true := by
  exact sh _ _ he hr (to_earlier ((Witness.length_free he).trans (Witness.length_free hr.1).symm)
    (Move.sorted_edge he) (Move.sorted_edge hr.1) (fun z => of_decide_eq_true (at_point h z)))

theorem all_counts (e : Edge) (t : Nat) (h : 33 ≤ t) : cnt t e = e.length := by
  have full : e.filter (first t) = e := by
    apply List.filter_eq_self.mpr
    intro x _
    exact decide_eq_true (by omega : x.val < t)
  rw [cnt,full]

theorem test_against {ref e : Edge} {m : Nat} (h : testOn (against ref m) e = true)
    (t : Nat) : m * cnt t ref + (4-m) * cnt t e ≤ cnt t points := by
  cases t with
  | zero =>
    have z (x : Edge) : cnt 0 x = 0 := by simp [cnt,first]
    simp [z]
  | succ t =>
    by_cases small : t < 33
    · exact of_decide_eq_true (at_point h ⟨t,small⟩)
    · have h' : m * cnt 33 ref + (4-m) * cnt 33 e ≤ cnt 33 points :=
        of_decide_eq_true (at_point h 32)
      simp only [all_counts _ 33 (by decide)] at h'
      simpa only [all_counts _ (t+1) (by omega)] using h'

theorem forced_deadline {F : Family} (sh : Shifted F) (nf : NoFour F)
    {ref : Edge} (hr : Member F ref) {e : Edge} (he : e ∈ allEdges)
    (h : (testOn (against ref 1) e || testOn (against ref 2) e ||
          testOn (against ref 3) e) = true) : F e = false := by
  cases m : F e with
  | false => rfl
  | true =>
    have me : Member F e := ⟨he,m⟩
    exfalso
    simp only [Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact no_four sh nf hr me me me (by intro t; have := test_against h t; omega)
    · exact no_four sh nf hr hr me me (by intro t; have := test_against h t; omega)
    · exact no_four sh nf hr hr hr me (by intro t; have := test_against h t; omega)

/-- Exact compulsory-miss count at the low Q-absent pivot. -/
theorem later_X : num (later X) 2658888 = 18432 ∧ volume (plan 2658888) = 24576 ∧
    size (plan 2658888) = 8 := by decide +kernel

theorem forced_X {F : Family} (sh : Shifted F)
    (low : 100 * holes F 2658888 ≤ 67 * 24576) : Member F X := by
  refine ⟨present_edges.2.2,?_⟩
  cases m : F X with
  | true => rfl
  | false =>
    have bound : num (later X) 2658888 ≤ holes F 2658888 := by
      rw [num_eq]
      apply (compare_filters _ _ _ ?_).1
      intro e he hx
      obtain ⟨sub,sz⟩ := realize_mem (p:=plan 2658888) he
      rw [sites_plan] at sub
      have hm : e ∈ allEdges := (mem_picks _ _ _).mpr ⟨sub,sz.trans later_X.2.2⟩
      simp only [forced_missing sh present_edges.2.2 m hm hx,Bool.not_false]
    rw [later_X.1] at bound
    omega

end EMC.U
#print axioms EMC.U.forced_deadline
#print axioms EMC.U.forced_X
#check EMC.U.forced_X
