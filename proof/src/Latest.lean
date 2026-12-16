import Budget
namespace EMC.U.Projection
open Deadline
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def Asc (xs : Edge) := xs.Pairwise fun i j => i.val < j.val
theorem cnt_mono (e : Edge) {i j : Nat} (h : i ≤ j) : cnt i e ≤ cnt j e := by
  induction e with
  | nil => exact Nat.le_refl _
  | cons x e ih =>
    unfold cnt at *
    rw [List.filter_cons,List.filter_cons]
    simp only [first,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem prefix_take {e : Edge} (asc : Asc e) (j t : Nat) :
    cnt t (e.take j) = min j (cnt t e) := by
  induction e generalizing j with
  | nil => simp [cnt]
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp asc
    cases j with
    | zero => simp [cnt]
    | succ j =>
      by_cases hx : x.val < t
      · have ok : first t x = true := decide_eq_true hx
        have h := ih tail j
        simp only [cnt,List.take_succ_cons,List.filter_cons,ok,↓reduceIte,List.length_cons] at h ⊢
        omega
      · have none : xs.filter (first t) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy k
          exact hx (Nat.lt_trans (le y hy) (of_decide_eq_true k))
        have nil : (xs.take j).filter (first t) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro y hy k
          exact hx (Nat.lt_trans (le y (List.take_sublist j xs |>.subset <| hy)) (of_decide_eq_true k))
        simp [cnt,first,hx,none,nil]

structure Drop where
  cutoff : Nat
  n : Nat

def latest (d : Drop) (x : Edge) :=
  x.take (cnt d.cutoff x - d.n) ++ x.drop (cnt d.cutoff x)

theorem latest_sub (d : Drop) (x : Edge) : (latest d x).Sublist x := by
  conv => rhs; rw [← List.take_append_drop (cnt d.cutoff x) x]
  have h := List.take_sublist (cnt d.cutoff x - d.n) (x.take (cnt d.cutoff x))
  rw [List.take_take,Nat.min_eq_left (Nat.sub_le _ _)] at h
  exact h.append (List.Sublist.refl _)

theorem prefix_latest (d : Drop) {x : Edge} (asc : Asc x) (ok : d.n ≤ cnt d.cutoff x) (t : Nat) :
    cnt t (latest d x) = if t ≤ d.cutoff then min (cnt t x) (cnt d.cutoff x - d.n)
      else cnt t x - d.n := by
  have eq : cnt t x = cnt t (x.take (cnt d.cutoff x)) + cnt t (x.drop (cnt d.cutoff x)) := by
    unfold cnt; rw [← List.length_append,← List.filter_append,List.take_append_drop]
  rw [prefix_take asc] at eq
  have form : cnt t (latest d x) = cnt t (x.take (cnt d.cutoff x - d.n)) +
      cnt t (x.drop (cnt d.cutoff x)) := by rw [latest,cnt,List.filter_append,List.length_append];rfl
  rw [form,prefix_take asc]
  split
  · rename_i h; have := cnt_mono x h; omega
  · rename_i h; have := cnt_mono x (show d.cutoff ≤ t by omega); omega

/-- All deletions concern sites in the cutoff prefix. -/
def Allowed (d : Drop) (x y : Edge) : Prop :=
  y.Sublist x ∧ cnt d.cutoff y + d.n = cnt d.cutoff x

theorem gap {x y : Edge} (h : y.Sublist x) {i j : Nat} (le : i ≤ j) :
    cnt i x + cnt j y ≤ cnt i y + cnt j x := by
  unfold cnt
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    simp only [List.filter_cons,first,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega
  | cons_cons a _ ih =>
    simp only [List.filter_cons,first,decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

def Ahead (x y : Edge) := ∀ t, cnt t y ≤ cnt t x
theorem best_step {d : Drop} {x y z : Edge} (asc : Asc x) (ahead : Ahead x y)
    (legal : Allowed d y z) : d.n ≤ cnt d.cutoff x ∧ Ahead (latest d x) z := by
  obtain ⟨sub,eq⟩ := legal
  have cap := ahead d.cutoff
  have ok : d.n ≤ cnt d.cutoff x := by omega
  refine ⟨ok,?_⟩
  intro t
  rw [prefix_latest d asc ok]
  have at_t := ahead t
  split
  · rename_i h
    have := cnt_mono z h
    have le : cnt t z ≤ cnt t y := (sub.filter (first t)).length_le
    omega
  · rename_i h
    have := gap sub (show d.cutoff ≤ t by omega)
    omega

inductive Schedule : List Drop → Edge → Edge → Prop where
  | nil {x} : Schedule [] x x
  | cons {x y z d ds} : Allowed d x y → Schedule ds y z → Schedule (d::ds) x z

def run : List Drop → Edge → Edge
  | [], x => x
  | d::ds, x => run ds (latest d x)

theorem best {x y z : Edge} {ds : List Drop} (asc : Asc x) (ahead : Ahead x y)
    (s : Schedule ds y z) : Ahead (run ds x) z := by
  induction s generalizing x with
  | nil => exact ahead
  | @cons a b c d ds step _ ih =>
    exact ih (List.Pairwise.sublist (latest_sub d x) asc) (best_step asc ahead step).2

theorem tie_break {x y : Edge} {ds : List Drop} (asc : Asc x)
    (s : Schedule ds x y) (a : run ds x ∈ allEdges) (b : y ∈ allEdges) :
    Earlier (run ds x) y :=
  to_earlier ((Witness.length_free a).trans (Witness.length_free b).symm)
    (Move.sorted_edge a) (Move.sorted_edge b) (fun _ => best asc (fun _ => Nat.le_refl _) s _)
end EMC.U.Projection
#print axioms EMC.U.Projection.prefix_latest
#print axioms EMC.U.Projection.tie_break
#check EMC.U.Projection.tie_break
