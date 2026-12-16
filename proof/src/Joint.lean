import Margins

/-! Physical soundness for complete records, both with and without a
prescribed member. All inequalities refer to the same grid of draws. -/
namespace EMC.U.Dispatch
open Blocks Sampling Coupling
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def frozen : Nat → Stages → Option Edge
  | _, [] => some []
  | o, v::vs => do
    let s ← v.slots[0]?
    let a ← s.fixed
    let b ← frozen (o+v.b) vs
    pure (a.map (place o) ++ b)

def anchor : Region → Edge
  | .p1 => P
  | .q1 => Q
  | .q0low => X
  | .q0high => earlyA

theorem anchorMem (v : Region) : Assembly.Anchor v (anchor v) := by
  cases v
  · exact .p
  · exact .q
  · exact .high
  · exact .x

theorem frozenDraw {o vs z e} (ok : Listed vs) (h : frozen o vs = some e)
    (hz : z ∈ samples vs) : play 0 o vs z = e := by
  induction vs generalizing o z e with
  | nil => simpa [frozen,play] using h
  | cons v vs ih =>
    obtain ⟨x,hx,xs,hxs,rfl⟩ := splitSample hz
    rw [frozen] at h
    cases idx : v.slots[0]? with
    | none => simp [idx] at h
    | some s =>
      cases f : s.fixed with
      | none => simp [idx,f] at h
      | some a =>
        cases g : frozen (o+v.b) vs with
        | none => simp [idx,g] at h
        | some b =>
          have chosen := (slotGood (all_local v (ok v (by simp))) idx hx).2.1
          simp only [domain,f,List.mem_singleton] at chosen
          simp [idx,f,g] at h
          rw [play,chosen,ih (fun u hu => ok u (by simp [hu])) g hxs]
          exact h

def bills (vs : Stages) (j : Nat) (cs : List (Nat × Nat)) :=
  (cs.zipIdx j).map (fun p => bill vs p.2 p.1)

def funded (vs : Stages) (a j : Nat) (cs : List (Nat × Nat)) :=
  (cs.zipIdx j).all (fun p => payable vs a p.2 p.1)

theorem fees {vs a j cs} (ok : Listed vs) (h : funded vs a j cs = true)
    (F : Family) : total (bills vs j cs) (charge F) =
      total cs (fun p => p.2 * rate (holes F) p.1) := by
  induction cs generalizing j with
  | nil => rfl
  | cons p cs ih =>
    simp only [funded,List.zipIdx_cons,List.all_cons,Bool.and_eq_true] at h
    rw [bills,List.zipIdx_cons,List.map_cons,total,total]
    rw [(billSound ok h.1).2.2 F]
    exact congrArg (_ + ·) (ih (j:=j+1) h.2)

theorem provision {vs a j cs z F} (ok : Listed vs) (h : funded vs a j cs = true)
    (hz : z ∈ samples vs) {i : Nat} (lo : j ≤ i) (hi : i < j+cs.length) :
    Provided F (bills vs j cs) z (play i 0 vs z) := by
  have n : i-j < (cs.zipIdx j).length := by simp; omega
  have m := List.getElem_mem n
  rw [List.getElem_zipIdx, Nat.add_sub_of_le lo] at m
  have led := List.all_eq_true.mp h _ m
  exact ⟨(billSound ok led).2.1 z hz,.inr ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,rfl⟩⟩

theorem count_points (t : Nat) (h : t ≤ 33) : Deadline.cnt t points = t := by
  have h' : ∀ i : Fin 34, Deadline.cnt i.val points = i.val := by decide +kernel
  exact h' ⟨t,by omega⟩

theorem fits {ms vs z} (ok : Listed vs) (ready' : ready ms 0 0 vs = true)
    (hz : z ∈ samples vs) {a b c d} (layout : seats ms = [a,b,c,d]) :
    Deadline.Fits (play a 0 vs z) (play b 0 vs z) (play c 0 vs z) (play d 0 vs z) := by
  have aux (t : Nat) : Deadline.cnt t (play a 0 vs z) + Deadline.cnt t (play b 0 vs z) +
      Deadline.cnt t (play c 0 vs z) + Deadline.cnt t (play d 0 vs z) ≤ t := by
    have le := schedule ok ready' hz t
    rw [layout] at le
    simp only [total,Nat.zero_add,Nat.add_zero,Nat.sub_zero,Nat.add_assoc] at le ⊢
    exact le
  intro t
  by_cases small : t ≤ 33
  · rw [count_points t small]
    exact aux t
  · have bound := aux 33
    simp only [all_counts _ _ (show 33 ≤ t by omega),points_length]
    simpa only [all_counts _ 33 (Nat.le_refl _)] using bound

def canUse (v : Region) (vs : Stages) (n j i : Nat) :=
  (decide (j ≤ i) && decide (i < j+n)) || (i == 0 && frozen 0 vs == some (anchor v))

def passes (v : Region) (r : Job) (vs : Stages) (ms : List Nat) (j : Nat) :=
  (seats ms).length == 4 && ready ms 0 0 vs &&
  (seats ms).all (canUse v vs r.credits.length j) && funded vs r.a j r.credits

theorem four {α : Type} {xs : List α} (e : xs.length = 4) :
    ∃ a b c d, xs = [a,b,c,d] := by
  match xs with
  | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at e

theorem physical {v r vs ms j} (ok : Listed vs) (h : passes v r vs ms j = true) :
    Valid v r := by
  intro F sh nf facts
  simp only [passes,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨len,scheduled⟩,covered⟩,pay⟩ := h
  rw [← fees ok pay F]
  apply deadline_row sh nf _ (sample_pos ok)
  · intro z hz
    have each (i : Nat) (hi : i ∈ seats ms) :
        Provided F (bills vs j r.credits) z (play i 0 vs z) := by
      have use := covered i hi
      simp only [canUse,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at use
      rcases use with ⟨lo,up⟩|⟨rfl,fixed⟩
      · exact provision ok pay hz lo up
      · rw [frozenDraw ok fixed hz]
        exact ⟨((anchorMem v).mem facts).1,.inl ((anchorMem v).mem facts).2⟩
    obtain ⟨a,b,c,d,layout⟩ := four len
    exact ⟨_,_,_,_,fits ok scheduled hz layout,each a (by simp [layout]),
      each b (by simp [layout]),each c (by simp [layout]),each d (by simp [layout])⟩
  · intro s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    exact (billSound ok (List.all_eq_true.mp pay p hp)).1
end EMC.U.Dispatch
#print axioms EMC.U.Dispatch.physical
