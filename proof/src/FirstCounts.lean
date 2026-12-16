import SingleDraw
import BlockLayout
namespace EMC.U.Projection.Concrete.Blocks
open Sampling
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192
variable {n r : Nat} {f : Frame n}

def tiles (pool fixed : Edge) : List Tile := layout.map fun b =>
  ⟨b, pool.filter (fun x => unit x == b.coin), (fixed.filter (fun x => unit x == b.coin)).length⟩
theorem tiles_layout (pool fixed : Edge) : lanes (tiles pool fixed) = layout := by
  simp [lanes,tiles,Function.comp_def]

def validTiles (pool fixed : Edge) (r : Nat) :=
  let ts := tiles pool fixed
  good ts && free ts == pool && paid ts == code fixed && load ts + r == 8
def amount (pool fixed : Edge) (r : Nat) := packedCount (tiles pool fixed) r

theorem amount_ok (order : codes layout 8 = keys) {pool fixed : Edge} (nd : pool.Nodup)
    (ok : validTiles pool fixed r = true) :
    total (picks pool r) (fun y => price (code fixed + code y)) = amount pool fixed r := by
  simp only [validTiles,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨h,ef⟩,ep⟩,el⟩ := ok
  have v : checked (lanes (tiles pool fixed)) = true := by rw [tiles_layout,layout_checked]
  have loc : Located price (codes (lanes (tiles pool fixed)) (load (tiles pool fixed)+r)) 0 := by
    rw [el,tiles_layout,order]
    exact priced
  have e := score v h (ef.symm ▸ nd) (Nat.le_of_eq el) loc
  rw [ef,ep,Nat.mul_zero,Nat.shiftLeft_zero] at e
  exact e

def loose (f : Frame n) := (other f).map f.free
def validFirst (r : Nat) (f : Frame n) :=
  firstOnly f && (ways (marked f) r).all fun k =>
    (picks (marked f) k).all fun x => validTiles (loose f) (raw f x) (r-k)
def byFirst (r : Nat) (f : Frame n) :=
  total (ways (marked f) r) fun k =>
    total (picks (marked f) k) fun x => amount (loose f) (raw f x) (r-k)

theorem byFirst_ok (order : codes layout 8 = keys) (h : Valid r f)
    (ok : validFirst r f = true) : evaluate r f = (byFirst r f : Int) := by
  obtain ⟨hs,ok⟩ := Bool.and_eq_true_iff.mp ok
  have nd := (cut f).nodup_iff.mpr (List.nodup_finRange _)
  have pd : (loose f).Nodup := by
    have pool : f.pool.Nodup := (List.nodup_append.mp h.distinct).1
    exact pool.sublist (List.Sublist.map _ (show (other f).Sublist (List.finRange n) from List.filter_sublist))
  rw [payout h,reorder _ (cut f),← perm_total (split_picks nd r),sum_over,byFirst]
  apply congrArg Int.ofNat
  apply Sampling.congr
  intro k hk
  rw [joinLayer,sum_over]
  apply Sampling.congr
  intro x hx
  have valid := List.all_eq_true.mp (List.all_eq_true.mp ok _ hk) _ hx
  rw [← amount_ok order pd valid,loose,General.picks_map,Witness.total_map,Witness.total_map]
  apply Sampling.congr
  intro y hy
  have mem : x++y ∈ picks (marked f++other f) r := (split_picks nd r).mem_iff.mp
    (List.mem_flatMap.mpr ⟨k,hk,joined.mpr ⟨x,hx,y,hy,rfl⟩⟩)
  obtain ⟨sub,eq⟩ := (mem_picks _ _ _).mp mem
  exact congrArg price (separated h hs ((mem_picks _ _ _).mp hy).1.subset
    (General.canon_edge (nd.sublist sub) eq) (General.canon_perm (nd.sublist sub)))
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.byFirst_ok
