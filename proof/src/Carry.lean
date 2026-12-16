import OneProof

namespace EMC.U.Cuts.Carry
open Shadows
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option Elab.async false

/-- Add one fixed point by a chain of compare-and-exchange operations. -/
def place (x : Point) : Edge → Edge
  | [] => [x]
  | y :: ys => if x.val ≤ y.val then x :: place y ys else y :: place x ys

def put (extra xs : Edge) : Edge := extra.foldr place xs

theorem place_perm (x : Point) (ys : Edge) : (place x ys).Perm (x :: ys) := by
  induction ys generalizing x with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [place]
    by_cases h : x.val ≤ y.val
    · simp only [h,ite_true]
      exact List.Perm.cons _ (ih _)
    · simp only [h,ite_false]
      exact (List.Perm.cons _ (ih _)).trans (List.Perm.swap _ _ _)

theorem put_perm (zs xs : Edge) : (put zs xs).Perm (zs ++ xs) := by
  induction zs with
  | nil => exact List.Perm.refl _
  | cons x zs ih => exact (place_perm x _).trans (List.Perm.cons _ ih)

def sorted (xs : Edge) := xs.Pairwise (fun a b => a.val ≤ b.val)

theorem place_sorted (x : Point) {ys : Edge} (ok : sorted ys) : sorted (place x ys) := by
  induction ys generalizing x with
  | nil => exact List.Pairwise.cons (by simp) .nil
  | cons y ys ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ok
    rw [place]
    split
    · rename_i h
      refine List.Pairwise.cons ?_ (ih y tail)
      intro z hz
      rcases List.mem_cons.mp ((place_perm y ys).subset hz) with rfl|e
      · exact h
      · exact Nat.le_trans h (le z e)
    · rename_i h
      refine List.Pairwise.cons ?_ (ih x tail)
      intro z hz
      rcases List.mem_cons.mp ((place_perm x ys).subset hz) with rfl|e
      · exact Nat.le_of_not_ge h
      · exact le z e

theorem put_sorted (zs : Edge) {xs : Edge} (ok : sorted xs) : sorted (put zs xs) := by
  induction zs with
  | nil => exact ok
  | cons x zs ih => exact place_sorted _ ih

theorem put_eq {zs xs ys : Edge} (ok : sorted xs) (hy : ys ∈ allEdges)
    (perm : (zs ++ xs).Perm ys) : put zs xs = ys := by
  have points_sorted : points.Pairwise (fun a b => a.val ≤ b.val) := by decide +kernel
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ ab ba => Fin.ext (Nat.le_antisymm ab ba))
    (put_sorted zs ok) (points_sorted.sublist ((mem_picks _ _ _).mp hy).1)
    ((put_perm zs xs).trans perm)

theorem place_order {x y : Point} {xs ys : Edge} (h : x.val ≤ y.val) (e : Earlier xs ys) :
    Earlier (place x xs) (place y ys) := by
  induction xs generalizing ys x y with
  | nil =>
    cases ys with
    | nil => exact ⟨h,trivial⟩
    | cons => exact False.elim e
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim e
    | cons b ys =>
      rw [place,place]
      have c := e.1
      split <;> split <;> exact ⟨by omega, ih (by omega) e.2⟩

theorem put_order {xs ys : Edge} (zs : Edge) (e : Earlier xs ys) :
    Earlier (put zs xs) (put zs ys) := by
  induction zs with
  | nil => exact e
  | cons x zs ih => exact place_order (Nat.le_refl _) ih

theorem put_directed {xs ys : Edge} {b : Bool} (zs : Edge) (e : increasing b xs ys) :
    increasing b (put zs xs) (put zs ys) := by
  cases b <;> exact put_order _ e

/-- A two-block test suffices for the ordering in every fixed exterior context,
including fixed points between the blocks. Membership is a separate condition. -/
structure Local (s : Shape) (r : Bool) where
  src : Pair → Edge
  dst : Pair → Edge
  mono : ∀ x ∈ A s, ∀ y ∈ A s, precedes x y = true → increasing r (src x) (src y)
  step : ∀ x ∈ A s, ∀ y ∈ B s, y.1 ⊆ x.1 → x.2 ⊆ y.2 → increasing r (src x) (dst y)

def Local.extend {s r} (u : Local s r) (zs : Edge)
    (a : ∀ x ∈ A s, put zs (u.src x) ∈ allEdges)
    (b : ∀ y ∈ B s, put zs (u.dst y) ∈ allEdges) : Slice s r where
  src := put zs ∘ u.src
  dst := put zs ∘ u.dst
  src_ok := a
  dst_ok := b
  mono := fun x hx y hy d => put_directed zs (u.mono x hx y hy d)
  step := fun x hx y hy d g => put_directed zs (u.step x hx y hy d g)

end EMC.U.Cuts.Carry
#print axioms EMC.U.Cuts.Carry.put_eq
#print axioms EMC.U.Cuts.Carry.put_order
#print axioms EMC.U.Cuts.Carry.Local.extend
#check EMC.U.Cuts.Carry.Local.extend
