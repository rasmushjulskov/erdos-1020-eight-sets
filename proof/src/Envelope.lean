import SortedFree
import Plans

/-! All shuffles preserve counts at the ends of a block. Between
those ends, free sites, other marks and fourth sites partition each
prefix. These two facts suffice even for a cut inside a split block. -/
namespace EMC.U.Projection.Concrete
open Sampling Deadline Pricing
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n r : Nat} {f : Frame n} (s : Motion)

theorem fourth_count (q : Rename 25) {v : Frame 25} (h : Valid 6 v) (t : Nat) :
    fourths (budget s q h) t = cnt t (v.lasts.map s.act.go) := by
  rw [fourths,Frame.lasts,cnt_as_sum,Witness.total_map,Witness.total_map]
  apply groups_total s q h
  intro b hb
  rfl

theorem ends (p x : Point) :
    ((s.act.go x).val < start p ↔ x.val < start p) ∧
    ((s.act.go x).val < stop p ↔ x.val < stop p) := by
  have a := site_bounds x
  have b := site_bounds (s.act.go x)
  have c := intervals x p
  have d := site_bounds p
  have e := s.stays x
  have w := s.stop_eq x
  have same : start x = start p → stop x = stop p := by
    intro k
    unfold stop
    rw [k]
    unfold start at k ⊢
    split at k <;> split at k <;> split <;> omega
  omega

theorem unchanged (x : Edge) {t : Nat} (e : ∀ a : Point, (s.act.go a).val < t ↔ a.val < t) :
    cnt t (x.map s.act.go) = cnt t x := by
  rw [cnt,List.filter_map,List.length_map,cnt]
  apply congrArg List.length
  apply List.filter_congr
  intro a _
  simp [first,e]

theorem prefix_size {t : Nat} (h : t ≤ 33) : cnt t points = t := by
  have check : (List.range 34).all (fun i => cnt i points == i) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp check _ (List.mem_range.mpr (by omega : t < 34)))

theorem split_bands (bs : List (Band n)) (t : Nat) :
    cnt t ((bs.flatMap Band.all).map s.act.go) =
      cnt t ((bs.flatMap Band.held).map s.act.go) + cnt t ((bs.map Band.last).map s.act.go) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons,Band.all,List.map_append,cnt_add,ih,
      List.flatMap_cons,List.map_append,cnt_add,List.map_append,cnt_add,
      List.map_cons,List.map_cons,List.map_cons]
    rw [show s.act.go b.last :: (bs.map Band.last).map s.act.go =
          [s.act.go b.last] ++ (bs.map Band.last).map s.act.go from rfl,cnt_add]
    simp only [List.map_nil]
    omega

theorem partition (h : Valid r f) {t : Nat} (ht : t ≤ 33) :
    cnt t (f.pool.map s.act.go) + cnt t (f.firsts.map s.act.go) + cnt t (f.lasts.map s.act.go) = t := by
  have e : cnt t (f.sites.map s.act.go) = cnt t points :=
    ((full_pool s h).filter _).length_eq
  rw [Frame.sites,List.map_append,cnt_add,split_bands,← Nat.add_assoc,prefix_size ht] at e
  exact e

theorem available {a b c d : Nat} (ha : a ≤ d) (hb : b ≤ c+d) :
    min (6 + a) (max a (b-3)) ≤ min 9 c - 3 + d := by omega

theorem safe_floor {v : Frame 25} (h : Valid 6 v) (p : Point) :
    floorAt v p ≤ min 9 (cnt (p.val+1) (v.pool.map s.act.go)) - 3 +
      cnt (p.val+1) (v.lasts.map s.act.go) := by
  have bounds := site_bounds p
  have lo : start p ≤ p.val+1 := by omega
  have hi : p.val+1 ≤ stop p := by omega
  have lower := partition s h (show start p ≤ 33 by omega)
  have mid := partition s h (show p.val+1 ≤ 33 by omega)
  have upper := partition s h bounds.2.2
  have left (x : Edge) := unchanged s x (t:=start p) (fun a => (ends s p a).1)
  have right (x : Edge) := unchanged s x (t:=stop p) (fun a => (ends s p a).2)
  have a := cnt_mono (v.pool.map s.act.go) lo
  have b := cnt_mono (v.pool.map s.act.go) hi
  have c := cnt_mono (v.firsts.map s.act.go) hi
  have d := cnt_mono (v.lasts.map s.act.go) lo
  unfold floorAt
  dsimp only
  rw [← left v.lasts,← right v.lasts,← left v.firsts,← right v.firsts]
  apply available <;> omega

theorem checked_cap {v : Frame 25} (h : Valid 6 v) (ok : screened v = true) :
    capCheck (budget s (ordering s h) h) (unpack v.cap) = true := by
  rw [capCheck,Bool.and_eq_true]
  refine ⟨labels s _ h,List.all_eq_true.mpr ?_⟩
  intro p hp
  apply decide_eq_true
  rw [initial_count,fourth_count]
  exact Nat.le_trans (of_decide_eq_true (List.all_eq_true.mp ok _ hp)) (safe_floor s h p)

end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.checked_cap
