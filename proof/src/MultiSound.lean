import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
open Sampling
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n r k : Nat} {f : Frame n}

theorem same_drops {x y u : Small n} (hy : y ⊆ other f) (p : u.Perm (x++y)) :
    drops f u = drops f x := by
  apply List.map_congr_left
  intro b hb
  have eq : b.marks.filter (fun z => decide (z.1 ∈ u)) = b.marks.filter (fun z => decide (z.1 ∈ x)) := by
    apply List.filter_congr
    intro z hz
    have mem : z.1 ∈ inspected f := List.mem_flatMap.mpr ⟨b,hb,List.mem_map_of_mem hz⟩
    have no : z.1 ∉ y := by
      intro h
      have a := (List.mem_filter.mp (hy h)).2
      simp [mem] at a
    simp [p.mem_iff,List.mem_append,no]
  have same : b.hit u = b.hit x := by rw [Band.hit,Band.hit,eq]
  rw [Band.step,Band.step,Band.debt,Band.debt,same]

theorem split_raw {x y u : Small n} (hy : y ⊆ other f) (p : u.Perm (x++y)) :
    (raw f u).Perm (raw f x ++ y.map f.free) := by
  have e : f.bands.map (fun b => b.bonus u) = f.bands.map (fun b => b.bonus x) :=
    List.map_congr_left (fun _ hb => same_marks hy p hb)
  rw [raw,raw,List.flatMap_def,List.flatMap_def,e]
  apply ((p.map f.free).append_right _).trans
  rw [List.map_append,List.append_assoc,List.append_assoc]
  exact List.perm_append_comm.append_left _

theorem part_ok (order : codes layout 8 = keys) (h : Valid r f)
    {x : Small n} (sx : x.Sublist (marked f)) {v : Nat} (ok : part f k x = some v) :
    total ((picks (other f) k).map (x++·)) (fun w => price (code (output f (General.canon w)))) = v := by
  have nd := (cut f).nodup_iff.mpr (List.nodup_finRange _)
  have joined := sx.append (List.Sublist.refl (other f))
  have p := General.canon_perm (nd.sublist joined)
  have d : (raw f x++loose f).Nodup := by
    have hu : General.canon (x++other f) ∈ ground n (x++other f).length :=
      General.canon_edge (nd.sublist joined) rfl
    exact (split_raw (f:=f) (List.Subset.refl _) p).nodup_iff.mp
      (h.distinct.sublist (raw_sub f hu))
  have e := peel_ok (ds:=drops f x) (k:=k) order 40 d ok
  rw [← e,income,loose,General.picks_map,Witness.total_map,Witness.total_map]
  apply Sampling.congr
  intro y hy
  have sub := ((mem_picks _ _ _).mp hy).1
  have q := General.canon_perm (nd.sublist (sx.append sub))
  have a := canon_of_perm (split_raw (f:=f) sub.subset q)
  unfold output route token
  rw [a]
  exact congrArg (fun ds => price (code (run ds (General.canon (raw f x++y.map f.free)))))
    (same_drops sub.subset q)

theorem byMarks_ok (order : codes layout 8 = keys) (h : Valid r f)
    {v : Nat} (ok : byMarks r f = some v) : evaluate r f = (v : Int) := by
  have nd := (cut f).nodup_iff.mpr (List.nodup_finRange _)
  rw [payout h,reorder _ (cut f),← perm_total (split_picks nd r),sum_over]
  apply congrArg Int.ofNat
  apply added _ ok
  intro k hk w hw
  rw [joinLayer,sum_over]
  apply added _ hw
  intro x hx z hz
  exact part_ok order h ((mem_picks _ _ _).mp hx).1 hz

theorem multi_sound (order : codes layout 8 = keys) {i : Nat} (ok : multi i = true) :
    matchesMap i = true := by
  apply beq_iff_eq.mpr
  unfold multi at ok
  split at ok
  · rename_i h
    rw [ite_eq_left h]
    exact byMarks_ok order (six_valid _) (eq_of_beq ok)
  · rename_i h
    rw [ite_eq_right h]
    exact byMarks_ok order (seven_valid _) (eq_of_beq ok)
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.multi_sound
