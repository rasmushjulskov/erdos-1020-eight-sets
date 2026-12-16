import Branching
namespace EMC.U.Projection.Concrete.Blocks
open Sampling Deadline
set_option maxHeartbeats 5300000
set_option maxRecDepth 8192
variable {x y : Edge} {a : Point} {c n : Nat}

theorem canon_of_perm (p : x.Perm y) : General.canon x = General.canon y := by
  have e : General.mask x = General.mask y := by
    funext i
    exact decide_eq_decide.mpr p.mem_iff
  rw [General.canon,General.canon,e]

def high (c : Nat) : Edge → Option Point
  | [] => none
  | a::xs =>
    let tail := high c xs
    if a.val < c then
      match tail with
      | none => some a
      | some b => if b.val ≤ a.val then some a else some b
    else tail

def Top (c : Nat) (a : Point) (xs : Edge) : Prop :=
  a.val < c ∧ ∀ z ∈ xs, z.val < c → z.val ≤ a.val
theorem high_ok (c : Nat) (xs : Edge) :
    match high c xs with
    | none => ∀ z ∈ xs, ¬ z.val < c
    | some a => a ∈ xs ∧ Top c a xs := by
  induction xs with
  | nil => simp [high]
  | cons a xs ih =>
    rw [high]
    cases e : high c xs with
    | none =>
      rw [e] at ih
      change ∀ z ∈ xs, ¬z.val < c at ih
      by_cases h : a.val < c
      · simp only [h,↓reduceIte,Top,List.mem_cons,true_or,true_and]
        intro z hz hz'
        rcases hz with rfl|u
        · exact Nat.le_refl _
        · exact False.elim (ih z u hz')
      · simp only [h,↓reduceIte]
        intro z hz
        rcases List.mem_cons.mp hz with rfl|u
        · exact h
        · exact ih z u
    | some b =>
      rw [e] at ih
      obtain ⟨mb,lt,hb⟩ : b ∈ xs ∧ Top c b xs := ih
      by_cases h : a.val < c
      · by_cases ba : b.val ≤ a.val
        · simp only [h,ba,↓reduceIte,Top,List.mem_cons,true_or,true_and]
          intro z hz hz'
          rcases hz with rfl|u
          · exact Nat.le_refl _
          · exact Nat.le_trans (hb z u hz') ba
        · simp [h,ba,mb,Top,lt,show a.val ≤ b.val by omega];exact hb
      · simp [h,mb,Top,lt];exact hb

theorem high_some (e : high c x = some a) : a ∈ x ∧ Top c a x := by
  have h := high_ok c x
  rw [e] at h
  exact h

theorem Top.sub (h : Top c a x) (s : y ⊆ x) : Top c a y :=
  ⟨h.1,fun z hz => h.2 z (s hz)⟩

theorem drop_last (nd : (a::x).Nodup) (top : Top c a (a::x)) (n : Nat) :
    latest ⟨c,n+1⟩ (General.canon (a::x)) =
    latest ⟨c,n⟩ (General.canon x) := by
  have p := General.canon_perm nd
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp (p.mem_iff.mpr (List.mem_cons_self ..))
  have asc : Asc (General.canon (a::x)) :=
    List.Pairwise.sublist (show (General.canon (a::x)).Sublist points from List.filter_sublist)
      (show Asc points by unfold Asc; decide +kernel)
  rw [e] at asc p ⊢
  have q : (l++r).Perm x := (List.Perm.cons_inv (List.perm_middle.symm.trans p))
  have order := List.pairwise_append.mp asc
  have left : l.filter (first c) = l := List.filter_eq_self.mpr fun z hz =>
    decide_eq_true (Nat.lt_trans (order.2.2 z hz a (List.mem_cons_self ..)) top.1)
  have right : r.filter (first c) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z hz hz'
    have h := (List.pairwise_cons.mp order.2.1).1 z hz
    exact Nat.not_le.mpr h (top.2 z (p.subset (List.mem_append.mpr
      (Or.inr (List.mem_cons_of_mem _ hz)))) (of_decide_eq_true hz'))
  have sort : General.canon x = l++r := by
    have q' := (General.canon_perm (List.nodup_cons.mp nd).2).trans q.symm
    have sub : (l++r).Sublist (l++a::r) :=
      (List.Sublist.refl _).append (List.Sublist.cons _ (.refl _))
    exact q'.eq_of_pairwise (le:=fun (i j : Point) => i.val < j.val)
      (fun _ _ _ _ h1 h2 => False.elim (Nat.lt_asymm h1 h2))
      (List.Pairwise.sublist (show (General.canon x).Sublist points from List.filter_sublist)
        (show Asc points by unfold Asc; decide +kernel)) (asc.sublist sub)
  have ha : first c a = true := decide_eq_true top.1
  have l1 : cnt c (l++a::r) = l.length+1 := by
    simp [cnt,List.filter_append,left,ha,right]
  have l2 : cnt c (l++r) = l.length := by simp [cnt,List.filter_append,left,right]
  rw [sort,latest,latest,l1,l2,Nat.add_sub_add_right,
    List.take_append_of_le_length (Nat.sub_le _ _),List.take_append_of_le_length (Nat.sub_le _ _),
    List.drop_left,List.drop_append,List.drop_eq_nil_of_le (by omega),Nat.add_sub_cancel_left]
  rfl
end EMC.U.Projection.Concrete.Blocks
