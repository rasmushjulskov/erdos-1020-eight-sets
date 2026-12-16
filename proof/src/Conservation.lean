import AllocationProof

/-! Compare the selected sites with the actual grant in a shuffled band.
Before the last site only triggered marks are used. Afterwards the
scheduled deletions reduce its net contribution to at most one. -/
namespace EMC.U.Projection.Concrete
open Sampling Deadline
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n r : Nat} {f : Frame n} {u : Small n} {b : Band n} (s : Motion) (q : Rename n)

theorem all_hits (u : Small n) (b : Band n) (t : Nat) :
    cnt t (((b.marks.filter fun z => decide (z.1 ∈ renamed q u)).map Prod.snd).map s.act.go) =
      pay u t (b.marks.map (moveMark s q)) := by
  rw [cnt_as_sum]
  simp only [Witness.total_map,pay,Sampling.restricted]
  apply Sampling.congr
  intro z _
  simp [one,site,moveMark,member_back]
  rfl

theorem band_count (u : Small n) (hb : b.ok = true) (t : Nat) :
    cnt t ((b.bonus (renamed q u)).map s.act.go) ≤
    grant u t (moved s q b hb) + cancelled s t (renamed q u) b := by
  change _ ≤ (if (s.act.go b.last).val < t then 1 else pay u t (b.marks.map (moveMark s q))) +
      (if (s.act.go b.last).val < t then b.debt (renamed q u) else 0)
  by_cases le : (s.act.go b.last).val < t
  · rw [ite_eq_left le,ite_eq_left le]
    apply Nat.le_trans (List.length_filter_le _ _)
    rw [List.length_map,Band.bonus,Band.debt]
    cases b.hit (renamed q u) <;> simp [Nat.add_comm]
  · rw [ite_eq_right le,ite_eq_right le,Nat.add_zero,Band.bonus]
    split
    · rw [List.map_cons,List.map_nil,singleton,ite_eq_right le]
      exact Nat.zero_le _
    · rw [← all_hits]
      exact ((((b.sub _).map _).map _).filter _).length_le

theorem bonus_total (h : Valid r f) (u : Small n) (t : Nat) :
    cnt t ((f.bands.flatMap fun b => b.bonus (renamed q u)).map s.act.go) ≤
    total (groups s q h) (grant u t) + total f.bands (cancelled s t (renamed q u)) := by
  let val := fun b : Band n => if (s.act.go b.last).val < t then 1 else
        pay u t (b.marks.map (moveMark s q))
  rw [groups_total s q h (grant u t) val (fun _ _ => rfl),← Sampling.add,List.map_flatMap,sum_flat]
  exact Sampling.mono _ (fun b hb => band_count s q u (h.each _ hb) t)

theorem trace (h : Valid r f) (hu : u ∈ ground n r) {x : Edge}
    (eq : x.Perm ((output f (renamed q u)).map s.act.go)) :
    TraceOK (budget s q h) u x := by
  have renamed_mem : renamed q u ∈ ground n r :=
    (rename_perm q r).mem_iff.mp (List.mem_map_of_mem hu)
  apply trace_iff.mpr
  intro t
  have cut := (output_valid h renamed_mem).2 s t
  rw [raw,List.map_append,cnt_add,free_pay s q f hu] at cut
  have bonuses := bonus_total s q h u t
  rw [cnt,(eq.filter _).length_eq]
  change cnt t ((output f (renamed q u)).map s.act.go) ≤
    pay u t (unreserved s q f) + total (groups s q h) (grant u t)
  omega
end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.trace
