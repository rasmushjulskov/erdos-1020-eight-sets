import Projection
import Literals
namespace EMC.U.Projection
open Sampling Deadline
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n r : Nat}
/-! Projection prefix budgets. No assumption of injectivity of output
sets. Multiple reserved groups can share marks. Each marked site is
paid for by at most one of the four disjoint input sets. -/
abbrev Mark (n : Nat) := Fin n × Point
def site (t : Nat) (z : Mark n) : Nat := if z.2.val < t then 1 else 0
def one (a : Small n) (t : Nat) (z : Mark n) : Nat :=
  if z.1 ∈ a then site t z else 0

def pay (a : Small n) (t : Nat) (zs : List (Mark n)) := total zs (one a t)
def capacity (t : Nat) (zs : List (Mark n)) := total zs (site t)

variable {a b c d : Small n}
theorem sum_four {α : Type} (xs : List α) (f g h k : α → Nat) :
    total xs f + total xs g + total xs h + total xs k =
    total xs (fun x => f x + g x + h x + k x) := by
  simp only [Sampling.add]

theorem disjoint_pay (ab : disj a b) (ac : disj a c) (ad : disj a d)
    (bc : disj b c) (bd : disj b d) (cd : disj c d) (t : Nat) (zs : List (Mark n)) :
    pay a t zs + pay b t zs + pay c t zs + pay d t zs ≤ capacity t zs := by
  unfold pay capacity
  rw [sum_four]
  apply mono
  intro z _
  by_cases ha : z.1 ∈ a
  · simp [one,ha,ab _ ha,ac _ ha,ad _ ha]
  by_cases hb : z.1 ∈ b
  · simp [one,ha,hb,bc _ hb,bd _ hb]
  by_cases hc : z.1 ∈ c
  · simp [one,ha,hb,hc,cd _ hc]
  by_cases hd : z.1 ∈ d <;> simp [one,ha,hb,hc,hd]

structure Group (n : Nat) where
  marks : List (Mark n)
  last : Point
  three : marks.length = 3
  earlier : ∀ z ∈ marks, z.2.val < last.val

def grant (a : Small n) (t : Nat) (g : Group n) :=
  if g.last.val < t then 1 else pay a t g.marks
def reserved (t : Nat) (g : Group n) :=
  capacity t g.marks + if g.last.val < t then 1 else 0

theorem grant_max (ab : disj a b) (ac : disj a c) (ad : disj a d)
    (bc : disj b c) (bd : disj b d) (cd : disj c d) (t : Nat) (g : Group n) :
    grant a t g + grant b t g + grant c t g + grant d t g ≤ reserved t g := by
  by_cases e : g.last.val < t
  · have eq : capacity t g.marks = 3 := by
      rw [capacity,Sampling.congr _ (g:=fun _ => 1)
        (fun z hz => by simp [site,Nat.lt_trans (g.earlier z hz) e]),const,g.three]
    simp [reserved,grant,e,eq]
  · simpa only [reserved,grant,e,↓reduceIte,Nat.add_zero] using disjoint_pay ab ac ad bc bd cd t g.marks

/-- At each prefix, active lists are sublists of marked sites triggered
by the input. Deletions can come from any group. At and after a group's
last site, charge all the deletions it scheduled. -/
def addCount (t : Nat) (g : Group n) (active : List (Mark n)) :=
  if active.isEmpty then (if g.last.val < t then 1 else 0) else capacity t active
def dueDrops (t : Nat) (g : Group n) (active : List (Mark n)) :=
  if g.last.val < t then active.length - 1 else 0

theorem net (a : Small n) (t : Nat) (g : Group n) (active : List (Mark n))
    (sub : active.Sublist g.marks) (trigger : ∀ z ∈ active, z.1 ∈ a) :
    addCount t g active ≤ grant a t g + dueDrops t g active := by
  have act : capacity t active = pay a t active := by
    exact Sampling.congr active (fun z hz => by simp [one,trigger z hz])
  have le : pay a t active ≤ pay a t g.marks := by
    have aux {xs ys : List (Mark n)} (h : xs.Sublist ys) : pay a t xs ≤ pay a t ys := by
      unfold pay
      induction h with
      | slnil => exact Nat.le_refl _
      | cons _ _ ih => rw [total]; omega
      | cons_cons _ _ ih => rw [total,total]; omega
    exact aux sub
  have size : capacity t active ≤ active.length := by
    have h := Sampling.mono active (f:=site t) (g:=fun _ => 1) (fun z _ => by unfold site; split <;> decide)
    simpa only [capacity,const,Nat.mul_one] using h
  unfold addCount grant dueDrops
  by_cases endpt : g.last.val < t <;> simp only [endpt,↓reduceIte] <;> split <;> omega

structure Allocation (n : Nat) where
  free : List (Mark n)
  groups : List (Group n)
  space : ∀ t, capacity t free + total groups (reserved t) ≤ cnt t points

def TraceOK (L : Allocation n) (a : Small n) (out : Edge) : Prop :=
  ∃ keep : Group n → List (Mark n),
    (∀ g ∈ L.groups, (keep g).Sublist g.marks ∧ ∀ z ∈ keep g, z.1 ∈ a) ∧
    ∀ t, cnt t out + total L.groups (fun g => dueDrops t g (keep g)) ≤
      pay a t L.free + total L.groups (fun g => addCount t g (keep g))

theorem allowance {L : Allocation n} {out : Edge} (ok : TraceOK L a out) (t : Nat) :
    cnt t out ≤ pay a t L.free + total L.groups (grant a t) := by
  obtain ⟨keep,rule,counts⟩ := ok
  have h := Sampling.mono L.groups
    (f:=fun g => addCount t g (keep g)) (g:=fun g => grant a t g + dueDrops t g (keep g))
    (fun g hg => net a t g _ (rule g hg).1 (rule g hg).2)
  rw [Sampling.add] at h
  have := counts t
  omega

theorem trace_budget {L : Allocation n} {w x y z : Edge}
    (aw : TraceOK L a w) (bx : TraceOK L b x) (cy : TraceOK L c y) (dz : TraceOK L d z)
    (ab : disj a b) (ac : disj a c) (ad : disj a d)
    (bc : disj b c) (bd : disj b d) (cd : disj c d) : Fits w x y z := by
  intro t
  have group : total L.groups (grant a t) + total L.groups (grant b t) +
      total L.groups (grant c t) + total L.groups (grant d t) ≤ total L.groups (reserved t) := by
    rw [sum_four]
    exact Sampling.mono _ (fun g _ => grant_max ab ac ad bc bd cd t g)
  have f := disjoint_pay ab ac ad bc bd cd t L.free
  have p := L.space t
  have u := allowance aw t
  have v := allowance bx t
  have s := allowance cy t
  have q := allowance dz t
  omega

def from_traces (L : Allocation n) (out : Small n → Edge)
    (legal : ∀ a ∈ ground n r, out a ∈ allEdges)
    (ok : ∀ a ∈ ground n r, TraceOK L a (out a)) : Lift n r :=
  ⟨out,legal,fun a ha b hb c hc d hd =>
    trace_budget (ok a ha) (ok b hb) (ok c hc) (ok d hd)⟩

end EMC.U.Projection
#print axioms EMC.U.Projection.from_traces
#check EMC.U.Projection.trace_budget
