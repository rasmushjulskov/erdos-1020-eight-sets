import LatestSite
namespace EMC.U.Projection.Concrete.Blocks
open Sampling
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {fixed pool : Edge} {a : Point} {c n k : Nat} {ds : List Drop}

def token (ds : List Drop) (fixed y : Edge) := price (code (run ds (General.canon (fixed++y))))
def income (ds : List Drop) (fixed pool : Edge) (k : Nat) :=
  total (picks pool k) (token ds fixed)

theorem compulsory (nd : (fixed++pool).Nodup) (top : Top c a (fixed++pool)) (ha : a ∈ fixed) :
    income (⟨c,n+1⟩::ds) fixed pool k =
    income (⟨c,n⟩::ds) (fixed.erase a) pool k := by
  apply Sampling.congr
  intro y hy
  have sub := (List.Sublist.refl fixed).append ((mem_picks _ _ _).mp hy).1
  have p := (List.perm_cons_erase ha).append_right y
  have h : Top c a (a::(fixed.erase a++y)) := top.sub (fun z hz => sub.subset (p.symm.subset hz))
  rw [token,token,canon_of_perm p,run,run]
  exact congrArg (fun t => price (code (run ds t))) (drop_last (p.nodup_iff.mp (nd.sublist sub)) h _)

theorem optional (nd : (fixed++pool).Nodup) (top : Top c a (fixed++pool)) (ha : a ∈ pool) :
    income (⟨c,n+1⟩::ds) fixed pool (k+1) =
    income (⟨c,n+1⟩::ds) fixed (pool.erase a) (k+1) +
    income (⟨c,n⟩::ds) fixed (pool.erase a) k := by
  have inv (y z : Edge) (p : y.Perm z) :
      token (⟨c,n+1⟩::ds) fixed y = token (⟨c,n+1⟩::ds) fixed z := by
    rw [token,token,canon_of_perm (p.append_left fixed)]
  rw [income,order_free (List.perm_cons_erase ha) _ _ inv,picks,Witness.total_append,Witness.total_map,
    income,income]
  congr 1
  apply Sampling.congr
  intro y hy
  have sub := (List.Sublist.refl fixed).append (List.Sublist.cons_cons a ((mem_picks _ _ _).mp hy).1)
  have p := (List.perm_cons_erase ha).append_left fixed
  have q : (fixed++a::y).Perm (a::(fixed++y)) := List.perm_middle
  have h : Top c a (a::(fixed++y)) :=
    top.sub (fun z hz => p.symm.subset (sub.subset (q.symm.subset hz)))
  rw [token,token,canon_of_perm q,run,run]
  exact congrArg (fun t => price (code (run ds t)))
    (drop_last (q.nodup_iff.mp ((p.nodup_iff.mp nd).sublist sub)) h _)

theorem zero_drop : income (⟨c,0⟩::ds) fixed pool k = income ds fixed pool k := by
  apply Sampling.congr
  intro y _
  rw [token,token,run,latest,Nat.sub_zero,List.take_append_drop]

theorem nothing_left : income ds fixed pool 0 = price (code (run ds (General.canon fixed))) := by
  rw [income,picks_zero,total,total,Nat.add_zero,token,List.append_nil]

theorem settled (order : codes layout 8 = keys) (nd : (fixed++pool).Nodup)
    (v : validTiles pool fixed k = true) : income [] fixed pool k = amount pool fixed k := by
  rw [income,← amount_ok order (List.nodup_append.mp nd).2.1 v]
  apply Sampling.congr
  intro y hy
  have sub := (List.Sublist.refl fixed).append ((mem_picks _ _ _).mp hy).1
  rw [token,run,code,perm_total (General.canon_perm (nd.sublist sub)),Witness.total_append]
  rfl
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.optional
