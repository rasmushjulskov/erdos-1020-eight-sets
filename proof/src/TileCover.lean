import TileIndex
namespace EMC.U.Cuts.ProductAxis
open Coordinate Carry Sampling Shadows
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Real (t : Tile) (k : Nat) (rest : Plan) : Prop where
  good : t.Good
  allowed : shape t.d ∈ shapes
  normal : Normal k
  shifted : Normal (dest k t.d)
  source : (rest ++ t.other ++ t.active).Perm (plan k)
  target : (rest ++ t.next).Perm (plan (dest k t.d))
  exactD : (t.i * volume (plan k)) ∣ common

namespace Real
variable {t : Tile} {k : Nat} {rest : Plan}
theorem sourceAll (h : Real t k rest) :
    ((t.spaces rest).flatMap t.orig).Perm (Var.repeated t.i k) := by
  refine (t.covering h.good rest).trans (copied t.i ?_)
  rw [← dist_bucket]
  exact dist_perm h.source

theorem targetAll (h : Real t k rest) :
    ((t.spaces rest).flatMap t.image).Perm (Var.repeated t.j (dest k t.d)) := by
  refine (t.landing h.good rest).trans (copied t.j ?_)
  rw [← dist_bucket]
  exact dist_perm h.target

theorem legal {l n : Nat} {x : Edge} (ok : Normal l) (m : x ∈ Var.repeated n l) :
    x ∈ allEdges := by
  obtain ⟨_,_,a⟩ := List.mem_flatMap.mp m
  exact ok.1 _ a

def slice (h : Real t k rest) (a : Context) (ha : a ∈ t.spaces rest) :
    Slice (shape t.d) t.right where
  src := t.face a
  dst := t.face a
  src_ok := fun _ hx => legal h.normal (h.sourceAll.subset
    (List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem hx⟩))
  dst_ok := fun _ hx => legal h.shifted (h.targetAll.subset
    (List.mem_flatMap.mpr ⟨a,ha,List.mem_map_of_mem hx⟩))
  mono := fun _ hx _ hy => Tile.monotone h.good (a:=a) (Tile.inside ha) hx hy
  step := fun _ hx _ hy => Tile.transfer h.good (a:=a) (Tile.inside ha) hx hy

def slices (h : Real t k rest) : List (Slice (shape t.d) t.right) :=
  (t.spaces rest).pmap (h.slice) (fun _ hz => hz)

theorem sizes (h : Real t k rest) :
    (t.spaces rest).length * t.src.length = t.i * volume (plan k) := by
  have p := h.sourceAll.length_eq
  simpa only [Tile.orig,Var.repeated,Draw.length_flat,List.length_map,const,List.length_range,
    bucket,realize_length] using p

theorem srcMap (h : Real t k rest) :
    h.slices.map (fun v => t.src.map v.src) = (t.spaces rest).map t.orig := by
  rw [slices,List.map_pmap]
  exact List.pmap_eq_map (f:=t.orig) (l:=t.spaces rest) (p:=fun x => x ∈ t.spaces rest) (fun _ hx => hx)

theorem dstMap (h : Real t k rest) :
    h.slices.map (fun v => t.dst.map v.dst) = (t.spaces rest).map t.image := by
  rw [slices,List.map_pmap]
  exact List.pmap_eq_map (f:=t.image) (l:=t.spaces rest) (p:=fun x => x ∈ t.spaces rest) (fun _ hx => hx)

def cover (h : Real t k rest) : Var.Cover k (dest k t.d) where
  shape := shape t.d
  allowed := h.allowed
  right := t.right
  us := h.slices
  pos := by
    have vol : 0 < volume (plan k) := by rw [← realize_length]; exact h.normal.2.1
    have x := Nat.mul_pos h.good.pos vol
    rw [← h.sizes] at x
    rw [slices,List.length_pmap]
    exact Nat.pos_of_mul_pos_right x
  srcPos := h.good.sp
  dstPos := h.good.dp
  i := t.i
  j := t.j
  source := by
    change (h.slices.flatMap (fun x => t.src.map x.src)).Perm _
    rw [List.flatMap_def,h.srcMap,← List.flatMap_def]
    exact h.sourceAll
  target := by
    change (h.slices.flatMap (fun x => t.dst.map x.dst)).Perm _
    rw [List.flatMap_def,h.dstMap,← List.flatMap_def]
    exact h.targetAll
  factor := common / (t.i * volume (plan k))
  exactFactor := by
    change _ = _ * (h.slices.length * t.src.length)
    rw [slices,List.length_pmap,h.sizes,Nat.div_mul_cancel h.exactD]

def entry (h : Real t k rest) : Entry k :=
  ⟨t.d,h.shifted,h.cover,rfl,rfl⟩

theorem placed (h : Real t k rest) {pre post : List Plan} {i : Plan} {c : Edge}
    (only : dist i = [c]) (repack : (rest ++ t.other).Perm (i ++ (pre++post).flatten)) :
    aligned (output c) (axis pre t.active post) h.entry.witness := by
  change Similar (h.slices.map fun v => t.src.map v.src)
    (copies t.i (sections (output c) (axis pre t.active post)))
  rw [h.srcMap,sections_eq pre post _ _ only]
  refine rearrange (g:=t.expectRow) (fun z hz => Tile.localRow h.good (a:=z) (Tile.inside hz)) ?_
  exact (Tile.sourceRows h.good rest).trans (copied _ ((dist_perm repack).map _))

end Real
end EMC.U.Cuts.ProductAxis
#print axioms EMC.U.Cuts.ProductAxis.Real.placed
