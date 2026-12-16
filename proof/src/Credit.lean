import Unbiased

/-! Exact prefix criterion for a projection.  All triggered marks may be
kept.  The contribution of a group becomes one at its last site, so the
deletion witnesses disappear.  An alternative for the initial clique
exists precisely when the proposed cap itself meets these inequalities. -/
namespace EMC.U.Projection
open Sampling Deadline
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {n : Nat} {a : Small n} {A : Allocation n} {e T : Edge}

def triggered (a : Small n) (g : Group n) :=
  g.marks.filter (fun z => decide (z.1 ∈ a))

theorem active_total (a : Small n) (g : Group n) (t : Nat) :
    capacity t (triggered a g) = pay a t g.marks := by
  rw [capacity,triggered,Sampling.restricted,pay]
  exact Sampling.congr _ (fun z _ => by simp [one])

theorem saturated (a : Small n) (g : Group n) (t : Nat) :
    addCount t g (triggered a g) = grant a t g + dueDrops t g (triggered a g) := by
  have act := active_total a g t
  by_cases h : g.last.val < t
  · have full : capacity t (triggered a g) = (triggered a g).length := by
      unfold capacity
      rw [Sampling.congr _ (g:=fun _ => 1) (fun z hz => by
        have lt := Nat.lt_trans (g.earlier z (List.mem_filter.mp hz).1) h
        simp [site,lt]),const,Nat.mul_one]
    rw [addCount,grant,dueDrops,full]
    cases triggered a g <;> simp [h,Nat.add_comm]
  · rw [addCount,grant,dueDrops,← act]
    cases triggered a g <;> simp [h,capacity,total]

def credit (A : Allocation n) (a : Small n) (t : Nat) :=
  pay a t A.free + total A.groups (grant a t)

theorem trace_iff : TraceOK A a e ↔ ∀ t, cnt t e ≤ credit A a t := by
  refine ⟨fun h t => allowance h t,fun h => ⟨triggered a,?_,?_⟩⟩
  · intro g _
    exact ⟨List.filter_sublist,fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2⟩
  · intro t
    rw [Sampling.congr A.groups (f:=fun g => addCount t g (triggered a g))
      (fun g _ => saturated a g t),Sampling.add,← Nat.add_assoc]
    exact Nat.add_le_add_right (h t) _

theorem credit_end (A : Allocation n) (a : Small n) (t : Nat) (h : 33 ≤ t) :
    credit A a t = credit A a 33 := by
  unfold credit
  congr 1
  · apply Sampling.congr
    intro z _
    have lt : z.2.val < t := by omega
    simp [one,site,lt,z.2.isLt]
  · apply Sampling.congr
    intro g _
    have lt : g.last.val < t := by omega
    simp [grant,lt,g.last.isLt]

def fitsAll (A : Allocation n) (a : Small n) (e : Edge) : Bool :=
  points.all fun i => decide (cnt (i.val+1) e ≤ credit A a (i.val+1))

theorem fitsAll_iff : fitsAll A a e = true ↔ TraceOK A a e := by
  rw [trace_iff,fitsAll,List.all_eq_true]
  refine ⟨fun h t => ?_,fun h i _ => decide_eq_true (h (i.val+1))⟩
  cases t with
  | zero =>
    have z : cnt 0 e = 0 := by simp [cnt,first]
    rw [z]; exact Nat.zero_le _
  | succ t =>
    by_cases small : t < 33
    · exact of_decide_eq_true (h ⟨t,small⟩ (by simp [points]))
    · have h33 : cnt 33 e ≤ credit A a 33 := of_decide_eq_true (h 32 (by simp [points]))
      rw [all_counts _ _ (by decide)] at h33
      rw [credit_end _ _ _ (by omega),all_counts _ _ (by omega)]
      exact h33

theorem later_uses_less (h : Earlier e T) (t : Nat) : cnt t T ≤ cnt t e := by
  induction e generalizing T with
  | nil => cases T <;> simp_all [Earlier]
  | cons x xs ih =>
    cases T with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      obtain ⟨le,tail⟩ := h
      have step := ih tail
      unfold cnt at step ⊢
      simp only [List.filter_cons,first,decide_eq_true_eq]
      split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem fallback_iff (ht : T ∈ allEdges) :
    (∃ e ∈ allEdges, TraceOK A a e ∧ Earlier e T) ↔ fitsAll A a T = true := by
  rw [fitsAll_iff]
  constructor
  · rintro ⟨e,_,h,le⟩
    exact trace_iff.mpr fun t => Nat.le_trans (later_uses_less le t) (allowance h t)
  · exact fun h => ⟨T,ht,h,Trace.earlier_refl _⟩

end EMC.U.Projection
#print axioms EMC.U.Projection.trace_iff
#print axioms EMC.U.Projection.fitsAll_iff
#print axioms EMC.U.Projection.fallback_iff
