import Distributions
namespace EMC.U.Cuts.ProductAxis
open Coordinate Carry Sampling
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem grid_append (u v : Grid) :
    Var.grid (u++v) = (Var.grid u).flatMap (fun x => (Var.grid v).map (x++·)) := by
  induction u with
  | nil => simp [Var.grid]
  | cons a u ih =>
    rw [List.cons_append,Var.grid,ih,Var.grid]
    simp only [List.flatMap_assoc,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def,
      List.cons_append]

def rows (g : Plan) (y : Edge) := (dist g).map (mix y)
def axis (pre : List Plan) (g : Plan) (post : List Plan) : Axis :=
  ⟨axes pre,dist g,axes post⟩

theorem sections_eq (pre post : List Plan) (g i : Plan) {c : Edge} (only : dist i = [c]) :
    sections (output c) (axis pre g post) =
      (dist (i ++ (pre++post).flatten)).map (rows g) := by
  rw [← foldGrid _ _ _ only,axes,List.map_append,grid_append]
  simp only [sections,axis,axes,List.map_flatMap,List.map_map,Function.comp_def,rows]
  apply congrArg (fun f => List.flatMap f _)
  funext x
  apply congrArg (fun f => List.map f _)
  funext y
  apply congrArg (fun f => List.map f _)
  funext a
  unfold output
  rw [List.flatten_append,List.flatten_cons,List.flatten_append]
  apply norm_eq
  have h := (mix_perm c (x.flatten ++ y.flatten)).append_right a
  refine List.Perm.trans ?_ h.symm
  simp only [List.append_assoc]
  exact List.Perm.append_left _ (List.Perm.append_left _ List.perm_append_comm)

theorem perm_inside {α β} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, (f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h x (by simp)).append (ih (fun y hy => h y (by simp [hy])))

def copies {α : Type} (n : Nat) (xs : List α) := (List.range n).flatMap (fun _ => xs)
theorem copied {α : Type} {xs ys : List α} (n : Nat) (h : xs.Perm ys) :
    (copies n xs).Perm (copies n ys) := perm_inside (fun _ _ => h)

theorem swapFlat {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → List γ) :
    (xs.flatMap fun x => ys.flatMap (f x)).Perm
      (ys.flatMap fun y => xs.flatMap (fun x => f x y)) := by
  have h := (transpose xs ys f).flatten
  simpa only [List.flatMap_def,List.map_map,Function.comp_def,List.map_flatten,
    List.flatten_flatten] using h

theorem prod_copies (xs ys : List Edge) (n : Nat) :
    (prod xs (copies n ys)).Perm (copies n (prod xs ys)) := by
  simp only [prod,copies,List.map_flatMap]
  exact swapFlat xs (List.range n) (fun x _ => ys.map (mix x))

theorem unmap {α β : Type} {f : α → β} {zs : List α} {ys : List β}
    (h : (zs.map f).Perm ys) : ∃ ws, zs.Perm ws ∧ ws.map f = ys := by
  generalize he : zs.map f = xs at h
  induction h generalizing zs with
  | nil => exact ⟨zs,List.Perm.refl _,he⟩
  | cons x _ ih =>
    obtain ⟨a,ws,rfl,rfl,eq⟩ := List.map_eq_cons_iff.mp he
    obtain ⟨us,p,hu⟩ := ih eq
    exact ⟨a::us,List.Perm.cons _ p,by rw [List.map_cons,hu]⟩
  | swap x y l =>
    obtain ⟨a,ws,rfl,rfl,eq⟩ := List.map_eq_cons_iff.mp he
    obtain ⟨b,us,rfl,rfl,hu⟩ := List.map_eq_cons_iff.mp eq
    exact ⟨b::a::us,List.Perm.swap _ _ _,by rw [List.map_cons,List.map_cons,hu]⟩
  | trans _ _ ih ig =>
    obtain ⟨ws,p,hw⟩ := ih he
    obtain ⟨us,q,hu⟩ := ig hw
    exact ⟨_,p.trans q,hu⟩

theorem rearrange {α : Type} {zs : List α} {f g : α → List Edge} {ys}
    (agree : ∀ x ∈ zs, (f x).Perm (g x)) (h : (zs.map g).Perm ys) :
    Similar (zs.map f) ys := by
  obtain ⟨ws,p,rfl⟩ := unmap h
  refine .perm (p.map _) ?_
  have t : ∀ x ∈ ws, (f x).Perm (g x) := fun x hx => agree _ (p.symm.subset hx)
  clear p agree h
  induction ws with
  | nil => exact .nil
  | cons x ws ih =>
    exact .pair (t x (by simp)) (ih (fun y hy => t y (by simp [hy])))

end EMC.U.Cuts.ProductAxis
