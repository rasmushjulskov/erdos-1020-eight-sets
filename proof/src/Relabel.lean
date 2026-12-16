import Frontier
namespace EMC.U.Projection.Concrete
open Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {α β : Type} {n r : Nat}

theorem assign [DecidableEq α] {xs ys : List α} (nd : xs.Nodup)
    (len : xs.length = ys.length) : ∃ f : α → α, xs.map f = ys := by
  induction xs generalizing ys with
  | nil => exact ⟨id,by simpa using len.symm⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      obtain ⟨nx,dx⟩ := List.nodup_cons.mp nd
      obtain ⟨f,h⟩ := ih dx (Nat.succ.inj len)
      let g := fun a => if a = x then y else f a
      have eq : xs.map g = xs.map f := List.map_congr_left (by
        intro a ha
        have ne : a ≠ x := by rintro rfl; contradiction
        simp [g,ne])
      exact ⟨g,by rw [List.map_cons,eq,h];simp [g]⟩

theorem map_injective {f : α → β} {l : List α} (h : (l.map f).Nodup)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) (e : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl|u <;> rcases List.mem_cons.mp hy with rfl|v
    · rfl
    · exact False.elim (h.1 (List.mem_map.mpr ⟨y,v,e.symm⟩))
    · exact False.elim (h.1 (List.mem_map.mpr ⟨x,u,e⟩))
    · exact ih h.2 u v

theorem nodup_map {f : α → β} {l : List α} (nd : l.Nodup)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun hx hy ne eq => ne (inj _ hx _ hy eq)) nd)

structure Rename (n : Nat) where
  go : Fin n → Fin n
  back : Fin n → Fin n
  left : ∀ x, back (go x) = x
  right : ∀ x, go (back x) = x
  perm : ((List.finRange n).map go).Perm (List.finRange n)

theorem Rename.inj (p : Rename n) {x y} (eq : p.go x = p.go y) : x = y :=
  (p.left x).symm.trans ((congrArg p.back eq).trans (p.left y))

theorem from_map (f : Fin n → Fin n) (p : ((List.finRange n).map f).Perm (List.finRange n)) :
    ∃ b : Rename n, b.go = f := by
  have inv (y : Fin n) : ∃ x, f x = y := by
    obtain ⟨x,_,e⟩ := List.mem_map.mp (p.mem_iff.mpr (List.mem_finRange y))
    exact ⟨x,e⟩
  let g := fun y => Classical.choose (inv y)
  have rg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (inv y)
  have lg (x) : g (f x) = x :=
    map_injective (p.nodup_iff.mpr (List.nodup_finRange n)) (List.mem_finRange _) (List.mem_finRange _) (rg _)
  exact ⟨⟨f,g,lg,rg,p⟩,rfl⟩

theorem arrange_list {l : List (Fin n)} (p : l.Perm (List.finRange n)) :
    ∃ b : Rename n, (List.finRange n).map b.go = l := by
  obtain ⟨f,e⟩ := assign (List.nodup_finRange _) p.length_eq.symm
  obtain ⟨b,h⟩ := from_map f (by rw [e];exact p)
  exact ⟨b,h.symm ▸ e⟩

def renamed (p : Rename n) (a : Small n) := General.canon (a.map p.go)

theorem member_back (p : Rename n) (a : Small n) (x : Fin n) :
    x ∈ renamed p a ↔ p.back x ∈ a := by
  rw [renamed,General.mem_canon,List.mem_map]
  exact ⟨by rintro ⟨i,h,rfl⟩; rw [p.left]; exact h, fun h => ⟨_,h,p.right _⟩⟩

theorem member_go (p : Rename n) (a : Small n) (x : Fin n) :
    p.go x ∈ renamed p a ↔ x ∈ a := by rw [member_back,p.left]

theorem members_eq {a b : Small n} (ha : a ∈ ground n r) (hb : b ∈ ground n r)
    (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b := by
  have eq (s : Small n) (hs : s ∈ ground n r) (e : ∀ x, x ∈ a ↔ x ∈ s) :
      (List.finRange n).filter (General.mask a) = s := by
    apply General.image_eq (List.nodup_finRange _) ((mem_picks _ _ _).mp hs).1
    intro x _
    simpa only [General.mask,decide_eq_true_eq] using e x
  exact (eq a ha (fun _ => Iff.rfl)).symm.trans (eq b hb h)

theorem rename_perm (p : Rename n) (r : Nat) :
    ((ground n r).map (renamed p)).Perm (ground n r) := by
  have d : (ground n r).Nodup := General.nd_edges n r
  have sub : (ground n r).map (renamed p) ⊆ ground n r := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact General.canon_edge (nodup_map (General.edge_nd (r:=r) hb)
      (fun _ _ _ _ h => p.inj h)) (by rw [List.length_map];exact ((mem_picks _ _ _).mp hb).2)
  have nd : ((ground n r).map (renamed p)).Nodup := by
    apply nodup_map d
    intro a ha b hb eq
    exact members_eq ha hb fun x => by rw [← member_go p a,eq,member_go]
  apply (List.perm_ext_iff_of_nodup nd d).mpr
  intro x
  refine ⟨fun h => sub h,fun h => ?_⟩
  apply Classical.byContradiction
  intro no
  have le := (List.nodup_cons.mpr (And.intro no nd)).length_le_of_subset
    (show x :: (ground n r).map (renamed p) ⊆ ground n r from by
      intro y hy;rcases List.mem_cons.mp hy with rfl|q; exact h;exact sub q)
  simp at le; omega
end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.rename_perm
