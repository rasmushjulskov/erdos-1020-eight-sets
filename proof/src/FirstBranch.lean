import Branching
namespace EMC.U.Projection.Concrete.Blocks
open Sampling
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {n r k : Nat} {f : Frame n} {x pool : Small n}
def finish (f : Frame n) (x pool : Small n) (k : Nat) : Option Nat :=
  let openSites := pool.map f.free
  let fixed := raw f x
  if validTiles openSites fixed k then some (amount openSites fixed k) else none

def combine (a b : Option Nat) : Option Nat :=
  a.bind fun x => b.bind fun y => some (x+y)

def visit (f : Frame n) : Nat → Small n → Small n → Nat → Option Nat
  | 0,_,_,_ => none
  | fuel+1,x,pool,k =>
    match next f x pool with
    | none => finish f x pool k
    | some a =>
      if a ∈ pool then
        match k with
        | 0 => none
        | t+1 => combine (visit f fuel x (pool.erase a) (t+1))
                         (visit f fuel (x++[a]) (pool.erase a) t)
      else none

theorem finish_eq (order : codes layout 8 = keys) (h : Valid r f) (hs : firstOnly f = true)
    (closed : next f x pool = none) (nd : (x++pool).Nodup)
    (s : pool.Sublist (List.finRange n)) (len : x.length+k = r)
    {v : Nat} (ok : finish f x pool k = some v) : paidSum f x pool k = v := by
  simp only [finish] at ok
  split at ok
  case isFalse => cases ok
  rename_i valid
  have pd : (pool.map f.free).Nodup := (List.nodup_append.mp h.distinct).1.sublist (s.map _)
  rw [← Option.some.inj ok,← amount_ok order pd valid,General.picks_map,Witness.total_map,paidSum]
  apply Sampling.congr
  intro y hy
  obtain ⟨sub,ly⟩ := (mem_picks _ _ _).mp hy
  have sub' : (x++y).Sublist (x++pool) := (List.Sublist.refl x).append sub
  have p := General.canon_perm (nd.sublist sub')
  have hu : General.canon (x++y) ∈ ground n r :=
    General.canon_edge (nd.sublist sub') (by rw [List.length_append,ly,len])
  have e : f.bands.map (fun b => b.bonus (General.canon (x++y))) = f.bands.map (fun b => b.bonus x) :=
    List.map_congr_left (fun _ hb => frozen_all p sub.subset hs closed hb)
  unfold gain
  apply congrArg price
  rw [output,no_debt hs _ (List.Subset.refl _),code,
    perm_total (General.canon_perm (h.distinct.sublist (raw_sub f hu))),raw,raw,
    code,code,Witness.total_append,Witness.total_append,List.flatMap_def,List.flatMap_def,e,
    perm_total (p.map f.free),List.map_append,Witness.total_append]
  omega

theorem visit_eq (order : codes layout 8 = keys) (h : Valid r f) (hs : firstOnly f = true)
    (fuel : Nat) (nd : (x++pool).Nodup) (s : pool.Sublist (List.finRange n)) (len : x.length+k = r)
    {v : Nat} (ok : visit f fuel x pool k = some v) : paidSum f x pool k = v := by
  induction fuel generalizing x pool k v with
  | zero => cases ok
  | succ fuel ih =>
    rw [visit] at ok
    split at ok
    · rename_i closed
      exact finish_eq order h hs closed nd s len ok
    · rename_i a ha
      split at ok
      case isFalse => cases ok
      rename_i mem
      cases k with
      | zero => cases ok
      | succ k =>
        simp only [combine,Option.bind_eq_some_iff,Option.some.injEq] at ok
        obtain ⟨l,hl,t,ht,e⟩ := ok
        have ss := (List.erase_sublist (a:=a)).trans s
        have d1 := nd.sublist ((List.Sublist.refl x).append (List.erase_sublist (a:=a)))
        have d2 : (x++[a]++pool.erase a).Nodup := by
          rw [List.append_assoc,List.cons_append,List.nil_append]
          exact ((List.perm_cons_erase mem).append_left x).nodup_iff.mp nd
        rw [split_sum _ _ _ _ mem,ih d1 ss len hl,ih d2 ss (by simp;omega) ht]
        exact e

theorem visit_all (order : codes layout 8 = keys) (h : Valid r f) (hs : firstOnly f = true)
    {v : Nat} (ok : visit f 7 [] (List.finRange n) r = some v) : evaluate r f = (v : Int) := by
  rw [payout h,reorder _ (.refl (List.finRange n))]
  exact congrArg Int.ofNat (visit_eq (x:=[]) (pool:=List.finRange n) (k:=r) order h hs 7 (List.nodup_finRange _) (.refl _) (by simp) ok)

def paired (i : Nat) :=
  firstOnly (sixAt i) && (visit (sixAt i) 7 [] (List.finRange 25) 6 == some (histogram i)) &&
    decide (i < 769)
theorem paired_sound (order : codes layout 8 = keys) {i : Nat} (ok : paired i = true) :
    matchesMap i = true := by
  simp only [paired,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  apply beq_iff_eq.mpr
  rw [ite_eq_left ok.2]
  exact visit_all order (six_valid _) ok.1.1 ok.1.2
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.paired_sound
