import Signatures
namespace EMC.U.Projection.Concrete
open Sampling
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
variable {α β : Type} {g ys : List α} {k r : Nat}

def ways (g : List α) (r : Nat) := List.range (min g.length r + 1)
def joinLayer (g ys : List α) (r k : Nat) :=
  (picks g k).flatMap (fun x => (picks ys (r-k)).map (x ++ ·))

theorem way {k : Nat} : k ∈ ways g r ↔ k ≤ g.length ∧ k ≤ r := by
  rw [ways,List.mem_range]; omega

theorem joined {z : List α} :
    z ∈ joinLayer g ys r k ↔ ∃ x ∈ picks g k, ∃ y ∈ picks ys (r-k), x ++ y = z := by
  simp only [joinLayer,List.mem_flatMap,List.mem_map]

theorem join_size [DecidableEq α] (nd : (g++ys).Nodup) {z : List α}
    (mem : z ∈ joinLayer g ys r k) : (z.filter (fun a => decide (a ∈ g))).length = k := by
  obtain ⟨x,hx,y,hy,rfl⟩ := joined.mp mem
  obtain ⟨sx,lx⟩ := (mem_picks _ _ _).mp hx
  have sy := ((mem_picks _ _ _).mp hy).1
  have right : y.filter (fun a => decide (a ∈ g)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha e
    exact (List.nodup_append.mp nd).2.2 a (of_decide_eq_true e) a (sy.subset ha) rfl
  rw [List.filter_append,right,List.append_nil,
      List.filter_eq_self.mpr (fun _ ha => decide_eq_true (sx.subset ha)),lx]

theorem split_picks [DecidableEq α] (nd : (g++ys).Nodup) (r : Nat) :
    ((ways g r).flatMap (joinLayer g ys r)).Perm (picks (g++ys) r) := by
  have unique : ((ways g r).flatMap (joinLayer g ys r)).Nodup := by
    apply flat_nodup _ List.nodup_range
    · intro k _
      apply flat_nodup _ (picks_nodup (List.nodup_append.mp nd).1 _)
      · intro x _
        exact nodup_map (picks_nodup (List.nodup_append.mp nd).2.1 _)
          (fun _ _ _ _ e => List.append_cancel_left e)
      · intro x hx y hy z zx zy
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp zx
        obtain ⟨v,_,eq⟩ := List.mem_map.mp zy
        exact List.append_inj_left eq.symm
          (((mem_picks _ _ _).mp hx).2.trans ((mem_picks _ _ _).mp hy).2.symm)
    · intro k _ j _ z m n
      exact (join_size nd m).symm.trans (join_size nd n)
  apply (List.perm_ext_iff_of_nodup unique (picks_nodup nd r)).mpr
  intro z
  rw [List.mem_flatMap,mem_picks]
  constructor
  · rintro ⟨k,hk,hz⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := joined.mp hz
    obtain ⟨sx,lx⟩ := (mem_picks _ _ _).mp hx
    obtain ⟨sy,ly⟩ := (mem_picks _ _ _).mp hy
    refine ⟨sx.append sy,?_⟩
    rw [List.length_append,lx,ly,Nat.add_sub_of_le (way.mp hk).2]
  · rintro ⟨hz,len⟩
    obtain ⟨x,y,rfl,sx,sy⟩ := List.sublist_append_iff.mp hz
    rw [List.length_append] at len
    refine ⟨x.length,way.mpr ⟨sx.length_le,by omega⟩,joined.mpr
      ⟨x,(mem_picks _ _ _).mpr ⟨sx,rfl⟩,y,(mem_picks _ _ _).mpr ⟨sy,by omega⟩,rfl⟩⟩

theorem sum_over (xs : List α) (w : α → List β) (f : β → Nat) :
    total (xs.flatMap w) f = total xs (fun a => total (w a) f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,Witness.total_append,ih,total]

end EMC.U.Projection.Concrete
