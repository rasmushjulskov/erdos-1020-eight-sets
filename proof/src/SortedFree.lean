import Conservation

/-! The free labels must be reassigned in physical order after each
shuffle. The assignment permutes the small uniform layer, and gives
a sharp count of the first nine free labels below any threshold. -/
namespace EMC.U.Projection.Concrete
open Sampling Deadline
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n r : Nat} {f : Frame n} (s : Motion)

theorem sorted_exists (h : Valid r f) :
    ∃ q : Rename n, Asc ((unreserved s q f).map Prod.snd) := by
  let loc := fun i => s.act.go (f.free i)
  let cmp := fun i j => decide ((loc i).val ≤ (loc j).val)
  obtain ⟨q,e⟩ := arrange_list (List.mergeSort_perm (List.finRange n) cmp)
  have pair := List.pairwise_mergeSort (le := cmp)
    (by intro i j k a b; exact decide_eq_true (Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
    (by intro i j; simp [cmp]; omega) (List.finRange n)
  rw [← e] at pair
  have weak : ((unreserved s q f).map Prod.snd).Pairwise (fun i j => i.val ≤ j.val) := by
    rw [unreserved,List.map_map]
    apply List.pairwise_map.mpr
    exact (List.pairwise_map.mp pair).imp (fun a => of_decide_eq_true a)
  have nd := (full_pool s h).nodup_iff.mpr (List.nodup_finRange _)
  rw [Frame.sites,List.map_append] at nd
  have unique := (unreserved_perm s q f).nodup_iff.mpr (List.nodup_append.mp nd).1
  exact ⟨q,(weak.and unique).imp fun a => Nat.lt_of_le_of_ne a.1 (fun e => a.2 (Fin.ext e))⟩

noncomputable def ordering (h : Valid r f) := Classical.choose (sorted_exists s h)
theorem ordered_free (h : Valid r f) :
    Asc ((unreserved s (ordering s h) f).map Prod.snd) :=
  Classical.choose_spec (sorted_exists s h)

variable {v : Frame 25} (q : Rename 25)
theorem initial_eq (h : Valid 6 v) :
    initialSites (budget s q h) = nineLabels.map (freeMark s q v) := by
  change ((List.finRange 25).map (freeMark s q v)).filter _ = _
  rw [List.filter_map]
  rfl

theorem labels (h : Valid 6 v) :
    ((initialSites (budget s q h)).map Prod.fst).isPerm nineLabels = true := by
  rw [initial_eq,List.map_map]
  change (nineLabels.map id).isPerm nineLabels = true
  rw [List.map_id]
  exact List.isPerm_iff.mpr (List.Perm.refl _)

theorem initial_count (h : Valid 6 v) (t : Nat) :
    capacity t (initialSites (budget s (ordering s h) h)) = min 9 (cnt t (v.pool.map s.act.go)) := by
  have nine : nineLabels = (List.finRange 25).take 9 := by decide +kernel
  rw [capacity_eq,initial_eq,nine,List.map_take,List.map_take]
  change cnt t (((unreserved s (ordering s h) v).map Prod.snd).take 9) = _
  rw [prefix_take (ordered_free s h),cnt,cnt,((unreserved_perm s (ordering s h) v).filter _).length_eq]

end EMC.U.Projection.Concrete
