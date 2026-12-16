import DeleteSum
import FirstBranch
namespace EMC.U.Projection.Concrete.Blocks
open Sampling
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {fixed pool : Edge} {a : Point} {c n k v : Nat} {ds : List Drop}

def leaf (fixed pool : Edge) (k : Nat) : Option Nat :=
  if validTiles pool fixed k then some (amount pool fixed k) else none

def peel : Nat → List Drop → Edge → Edge → Nat → Option Nat
  | 0,_,_,_,_ => none
  | fuel+1,ds,f,p,k =>
    match ds with
    | [] => leaf f p k
    | ⟨_,0⟩::tail => peel fuel tail f p k
    | ⟨c,n+1⟩::tail =>
      match high c (f++p) with
      | none => none
      | some a =>
        if a ∈ f then peel fuel (⟨c,n⟩::tail) (f.erase a) p k
        else
          match k with
          | 0 => leaf (run (⟨c,n+1⟩::tail) (General.canon f)) [] 0
          | j+1 => combine (peel fuel (⟨c,n+1⟩::tail) f (p.erase a) (j+1))
                           (peel fuel (⟨c,n⟩::tail) f (p.erase a) j)
theorem leaf_ok (order : codes layout 8 = keys) (nd : (fixed++pool).Nodup)
    (ok : leaf fixed pool k = some v) : income [] fixed pool k = v := by
  unfold leaf at ok
  split at ok
  · rename_i h
    exact (settled order nd h).trans (Option.some.inj ok)
  · cases ok

theorem single_ok (order : codes layout 8 = keys) (fixed : Edge)
    (ok : leaf fixed [] 0 = some v) : price (code fixed) = v := by
  unfold leaf at ok
  split at ok
  · rename_i h
    have e := (amount_ok order (List.nodup_nil) h).trans (Option.some.inj ok)
    simpa only [picks,total,code,Nat.add_zero] using e
  · cases ok

theorem peel_ok (order : codes layout 8 = keys) (fuel : Nat) (nd : (fixed++pool).Nodup)
    (ok : peel fuel ds fixed pool k = some v) : income ds fixed pool k = v := by
  induction fuel generalizing ds fixed pool k v with
  | zero => cases ok
  | succ fuel ih =>
    match ds with
    | [] => exact leaf_ok order nd ok
    | ⟨c,0⟩::tail => exact zero_drop.trans (ih nd ok)
    | ⟨c,n+1⟩::tail =>
      rw [peel] at ok
      cases h : high c (fixed++pool) with
      | none => rw [h] at ok; cases ok
      | some a =>
        rw [h] at ok
        obtain ⟨ha,top⟩ := high_some h
        by_cases mem : a ∈ fixed
        · simp only [mem,↓reduceIte] at ok
          have d := nd.sublist ((List.erase_sublist (a:=a)).append (List.Sublist.refl pool))
          exact (compulsory nd top mem).trans (ih d ok)
        · simp only [mem,↓reduceIte] at ok
          have ma := (List.mem_append.mp ha).resolve_left mem
          match k with
          | 0 => exact nothing_left.trans (single_ok order _ ok)
          | j+1 =>
            simp only [combine,Option.bind_eq_some_iff,Option.some.injEq] at ok
            obtain ⟨l,hl,t,ht,e⟩ := ok
            have d := nd.sublist ((List.Sublist.refl fixed).append (List.erase_sublist (a:=a)))
            rw [optional nd top ma,ih d hl,ih d ht,e]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.peel_ok
