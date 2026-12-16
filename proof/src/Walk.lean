import RouteMoves
import Variation
namespace EMC.U.Cuts.Walk
open Assembly.Transit
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem earlier_trans {x y z : Edge} (h : Earlier x y) (g : Earlier y z) : Earlier x z := by
  induction x generalizing y z with
  | nil => cases y <;> cases z <;> simp [Earlier] at *
  | cons a xs ih =>
    cases y with
    | nil => exact False.elim h
    | cons b ys =>
      cases z with
      | nil => exact False.elim g
      | cons c zs => exact ⟨Nat.le_trans h.1 g.1, ih h.2 g.2⟩

open scoped Classical in
noncomputable def lower (f : Edge → Nat) (y : Edge) : List Edge → Nat
  | [] => 0
  | x :: xs => max (if Earlier x y then f x else 0) (lower f y xs)

theorem below {xs : List Edge} {x y} (f : Edge → Nat) (h : x ∈ xs) (le : Earlier x y) :
    f x ≤ lower f y xs := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [lower]
    rcases List.mem_cons.mp h with rfl|e
    · simp only [le,ite_true]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem above (f : Edge → Nat) (y : Edge) (xs : List Edge) (n : Nat)
    (h : ∀ x ∈ xs, Earlier x y → f x ≤ n) : lower f y xs ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    rw [lower]
    refine Nat.max_le.mpr ⟨?_,ih h.2⟩
    split
    · exact h.1 ‹_›
    · exact Nat.zero_le _

theorem compose {k p j} (a : To k p) (b : To p j) : To k j := by
  refine ⟨a.1,b.2.1,?_⟩
  intro f g cross
  let mid := fun y => lower f y (bucket k)
  have first := a.2.2 f mid (fun _ hx _ _ le => below f hx le)
  have second := b.2.2 mid g (fun y _ z hz yz =>
    above f y (bucket k) _ (fun x hx xy => cross x hx z hz (earlier_trans xy yz)))
  apply Nat.le_of_mul_le_mul_left _ a.2.1.2.1
  rw [Nat.mul_left_comm, Nat.mul_left_comm (bucket p).length (bucket k).length]
  exact Nat.le_trans (Nat.mul_le_mul_left _ first)
    (by rw [Nat.mul_left_comm (bucket j).length (bucket k).length]
        exact Nat.mul_le_mul_left _ second)

theorem identical {k} (h : Normal k) : To k k := by
  refine ⟨h,h,?_⟩
  intro f g cross
  exact Nat.mul_le_mul_left _ (Sampling.mono _ (fun x hx => cross x hx x hx (Trace.earlier_refl x)))

def normal (k : Nat) :=
  let p := plan k
  let w := volume p
  size p == 8 && 0 < w && common % w == 0

theorem certified {k} (h : normal k = true) : Normal k := by
  simp only [normal,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  unfold Normal
  rw [bucket,realize_length]
  refine ⟨?_,h.1.2,Nat.dvd_of_mod_eq_zero h.2⟩
  intro e he
  obtain ⟨sub,sz⟩ := realize_mem he
  rw [sites_plan] at sub
  exact (mem_picks _ _ _).mpr ⟨sub,sz.trans h.1.1⟩

def run : List Nat → Nat → Nat → Bool
  | [], k, j => k == j && normal k
  | d :: ds, k, j => d < 10 && canMove d k && normal k && run ds (k-delta d) j

theorem sound {ds k j} (h : run ds k j = true) : To k j := by
  induction ds generalizing k with
  | nil =>
    simp only [run,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1 ▸ identical (certified h.2)
  | cons d ds ih =>
    simp only [run,Bool.and_eq_true,decide_eq_true_eq] at h
    have tails := ih h.2
    have hd : d ∈ axes := by
      change d ∈ List.range 10
      exact List.mem_range.mpr h.1.1.1
    exact compose (p:=k-delta d) ⟨certified h.1.2,tails.1,adjacent hd h.1.1.2⟩ tails

def checkPair (j : Nat) (b : Bool) (c : Cut) (w : List Nat × List Nat) :=
  if b then run w.1 c.p c.k && run w.2 c.p j
  else run w.1 c.k c.p && run w.2 j c.p

def checkAll (j : Nat) (b : Bool) : List Cut → List (List Nat × List Nat) → Bool
  | [], [] => true
  | c::cs, w::ws => checkPair j b c w && checkAll j b cs ws
  | _, _ => false

def Comp (j : Nat) (b : Bool) (c : Cut) : Prop :=
  if b then To c.p c.k ∧ To c.p j else To c.k c.p ∧ To j c.p

theorem all {j b cs ws} (ok : checkAll j b cs ws = true) :
    ∀ c ∈ cs, Comp j b c := by
  induction cs generalizing ws with
  | nil => simp
  | cons c cs ih =>
    cases ws with
    | nil => simp [checkAll] at ok
    | cons w ws =>
      rw [checkAll,Bool.and_eq_true] at ok
      rw [List.forall_mem_cons]
      refine ⟨?_,ih ok.2⟩
      cases b <;> simp only [checkPair,Comp,Bool.false_eq_true,ite_true,ite_false,Bool.and_eq_true] at ok ⊢ <;>
        exact ⟨sound ok.1.1,sound ok.1.2⟩

def Systems (j : Nat) (b : Bool) (cs : List Cut) : Prop :=
  ∀ c ∈ cs, Good j b c → ∃ A B : Vector → Nat, Nonempty (Var.System c.k A B) ∧ Agrees c A B

theorem realize {j t b cs} (comps : ∀ c ∈ cs, Comp j b c) (len : volume (plan j) = 24576)
    (small : t ≤ 100) (systems : Systems j b cs) : physical j t b cs := by
  intro c hc good
  obtain ⟨A,B,s,e⟩ := systems c hc good
  refine ⟨A,B,s,e,(realize_length _).trans len,?_⟩
  have cmp := comps c hc
  cases b
  · exact ⟨cmp.1,cmp.2,small⟩
  · exact cmp

end EMC.U.Cuts.Walk
#print axioms EMC.U.Cuts.Walk.realize
