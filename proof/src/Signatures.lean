import Unpack

/-! Free labels in the same block can be exchanged unless a band
inspects them. Deletions depend on the block sequence and the hit lists
alone, including when a deletion splits a block. -/
namespace EMC.U.Projection.Concrete
open Sampling Deadline
set_option maxHeartbeats 5400000
set_option maxRecDepth 8192
variable {n r : Nat} {f : Frame n} {u v : Small n} {x y : Edge}

def inspected (f : Frame n) := f.bands.flatMap fun b => b.marks.map Prod.fst
def signature (f : Frame n) (i : Fin n) :=
  (start (f.free i), if i ∈ inspected f then some i else none)

theorem detected (h : u.map (signature f) = v.map (signature f))
    {i : Fin n} (hi : i ∈ inspected f) (hu : i ∈ u) : i ∈ v := by
  have eq := List.mem_map_of_mem (f:=signature f) hu
  rw [h] at eq
  obtain ⟨j,hj,e⟩ := List.mem_map.mp eq
  have z := congrArg Prod.snd e
  simp only [signature,hi,ite_true] at z
  split at z
  · exact (Option.some.inj z) ▸ hj
  · contradiction

theorem same_hit (h : u.map (signature f) = v.map (signature f)) {b : Band n} (hb : b ∈ f.bands) :
    b.hit u = b.hit v := by
  have eq : b.marks.filter (fun z => decide (z.1 ∈ u)) = b.marks.filter (fun z => decide (z.1 ∈ v)) := by
    apply List.filter_congr
    intro z hz
    have mem : z.1 ∈ inspected f := List.mem_flatMap.mpr ⟨b,hb,List.mem_map_of_mem hz⟩
    exact decide_eq_decide.mpr ⟨detected h mem,detected h.symm mem⟩
  rw [Band.hit,Band.hit,eq]

theorem same_raw (h : u.map (signature f) = v.map (signature f)) :
    (raw f u).map start = (raw f v).map start := by
  have a := congrArg (List.map Prod.fst) h
  rw [List.map_map,List.map_map] at a
  have b : f.bands.map (fun b => b.bonus u) = f.bands.map (fun b => b.bonus v) := by
    apply List.map_congr_left
    intro b hb
    rw [Band.bonus,Band.bonus,same_hit h hb]
  rw [raw,raw,List.map_append,List.map_append,List.map_map,List.map_map,
    List.flatMap_def,List.flatMap_def,b]
  exact congrArg (· ++ _) a

theorem canonical_order (x : Edge) : ((General.canon x).map start).Pairwise (· ≤ ·) := by
  have asc : Asc (General.canon x) := List.Pairwise.sublist
    (show (General.canon x).Sublist points from List.filter_sublist)
    (show Asc points by unfold Asc; decide +kernel)
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ asc
  intro i j le
  have a := site_bounds i
  have b := site_bounds j
  have d := intervals i j
  omega

theorem prefix_agree (e : x.map start = y.map start) (p : Point) :
    cnt (start p) x = cnt (start p) y := by
  have num (a : Edge) : cnt (start p) a =
      ((a.map start).filter (fun k => decide (k < start p))).length := by
    rw [cnt,List.filter_map,List.length_map]
    apply congrArg List.length
    apply List.filter_congr
    intro z _
    have h := site_bounds z
    have k := site_bounds p
    have w := intervals z p
    simp only [first,Function.comp_apply,decide_eq_decide]
    omega
  rw [num,num,e]

theorem same_route {bs : List (Band n)} (h : u.map (signature f) = v.map (signature f))
    (sub : bs ⊆ f.bands) (e : x.map start = y.map start) :
    (route u bs x).map start = (route v bs y).map start := by
  induction bs generalizing x y with
  | nil => exact e
  | cons b bs ih =>
    have hb : b ∈ f.bands := sub (by simp)
    have debt : b.debt u = b.debt v := by rw [Band.debt,Band.debt,same_hit h hb]
    apply ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)) (x:=latest (b.step u) x) (y:=latest (b.step v) y)
    simp only [latest,Band.step,Band.cut,List.map_append,List.map_take,List.map_drop,e,debt,prefix_agree e]

theorem unit_agree {a b : Point} (e : start a = start b) : unit a = unit b := by
  by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3 <;>
    simp only [start,unit,ha,hb,↓reduceIte] at e ⊢
  · rw [e]
  · omega
  · omega
  · have eq : (a.val-3)/4 = (b.val-3)/4 := by omega
    rw [eq]

theorem same_code (e : x.map start = y.map start) : code x = code y := by
  induction x generalizing y with
  | nil => cases y with
    | nil => rfl
    | cons => simp at e
  | cons a xs ih =>
    cases y with
    | nil => simp at e
    | cons b ys =>
      simp only [List.map_cons,List.cons.injEq] at e
      change unit a + code xs = unit b + code ys
      rw [unit_agree e.1,ih e.2]

theorem interchangeable (h : Valid r f) (hu : u ∈ ground n r) (hv : v ∈ ground n r)
    (e : u.map (signature f) = v.map (signature f)) : code (output f u) = code (output f v) := by
  have a := (General.canon_perm (h.distinct.sublist (raw_sub f hu))).map start
  have b := (General.canon_perm (h.distinct.sublist (raw_sub f hv))).map start
  rw [same_raw e] at a
  apply same_code
  apply same_route e (List.Subset.refl _)
  exact (a.trans b.symm).eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm)
    (canonical_order _) (canonical_order _)
end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.interchangeable
