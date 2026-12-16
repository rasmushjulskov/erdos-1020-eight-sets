import Seats
namespace EMC.U.Dispatch
open Blocks Sampling
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def aligned (j : Nat) : Nat → Stages → Plan → Bool
  | _, [], [] => true
  | o, v::vs, (b,k)::p =>
    match v.slots[j]? with
    | none => false
    | some s => s.fixed.isNone && (s.size == k) && decide (o+v.b ≤ 33) &&
      (b == (List.range v.b).map (place o)) && aligned j (o+v.b) vs p
  | _, _, _ => false

def scale (j : Nat) (f : Blocks.Slot → Nat) : Stages → Nat
  | [] => 1
  | v::vs => match v.slots[j]? with
    | none => 0
    | some s => f s * scale j f vs

theorem support {j o vs p z} (ok : Listed vs) (h : aligned j o vs p = true)
    (hz : z ∈ samples vs) : play j o vs z ∈ realize p := by
  induction vs generalizing o p z with
  | nil => cases p <;> simp_all [aligned,play,realize]
  | cons v vs ih =>
    obtain ⟨x,hx,xs,hxs,rfl⟩ := splitSample hz
    match p with
    | [] => simp [aligned] at h
    | (b,k)::p =>
      rw [aligned] at h
      cases idx : v.slots[j]? with
      | none => simp [idx] at h
      | some s =>
        simp only [idx,Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨⟨⟨⟨_,rfl⟩,_⟩,rfl⟩,rest⟩ := h
        have g := all_local v (ok v (by simp))
        rw [play,realize,Dummy.picks_map]
        exact List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨_,(slotGood g idx hx).2.2,rfl⟩,
          List.mem_map.mpr ⟨_,ih (fun u hu => ok u (by simp [hu])) rest hxs,rfl⟩⟩

theorem decode {j o vs p e} (ok : Listed vs) (h : aligned j o vs p = true)
    (he : e ∈ realize p) :
    ∃ us : List Blocks.Target,
     inputs us = vs.map Blocks.Table.sample ∧
     (us.map Blocks.num).prod = scale j Blocks.Slot.num vs ∧
     (us.map den).prod = scale j Blocks.Slot.den vs * volume p ∧
     ∀ z ∈ samples vs, play j o vs z = e → accepts us z = true := by
  induction vs generalizing o p e with
  | nil =>
    cases p with
    | cons => simp [aligned] at h
    | nil =>
      refine ⟨[],rfl,rfl,rfl,?_⟩
      intro z hz
      simp only [samples,List.map_nil,Var.grid,List.mem_singleton] at hz
      subst z; intros; rfl
  | cons v vs ih =>
    match p with
    | [] => simp [aligned] at h
    | (b,k)::p =>
      rw [aligned] at h
      cases idx : v.slots[j]? with
      | none => simp [idx] at h
      | some s =>
        simp only [idx,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Option.isNone_iff_eq_none] at h
        obtain ⟨⟨⟨⟨free,rfl⟩,safe⟩,rfl⟩,rest⟩ := h
        rw [realize,Dummy.picks_map] at he
        obtain ⟨a,ha,ha'⟩ := List.mem_flatMap.mp he
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha'
        have listed := ok v (by simp)
        have g := all_local v listed
        obtain ⟨us,inp,n,d,hit⟩ := ih (fun u hu => ok u (by simp [hu])) rest hc
        let u : Blocks.Target := ⟨v,j,s,b,listed,List.mem_zipIdx_iff_getElem?.mpr idx,
          by simpa only [domain,free] using hb⟩
        refine ⟨u::us,?_,?_,?_,?_⟩
        · exact congrArg (v.sample :: ·) inp
        · rw [List.map_cons,List.prod_cons,n,scale,idx]; rfl
        · rw [List.map_cons,List.prod_cons,d,scale,idx,volume]
          simp only [den,u,domain,free,picks_length,List.length_range,List.length_map,
            Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
        · intro z hz eq
          obtain ⟨x,hx,xs,hxs,rfl⟩ := splitSample hz
          have selected := slotGood g idx hx
          rw [play] at eq
          have len : ((takeAt x j).map (place o)).length = (b.map (place o)).length := by
            simp only [List.length_map,((mem_picks _ _ _).mp selected.2.2).2,
              ((mem_picks _ _ _).mp hb).2]
          have same := readBack safe selected.2.2 hb (List.append_inj_left eq len)
          have next := hit xs hxs (List.append_inj_right eq len)
          rw [accepts,Bool.and_eq_true]
          exact ⟨beq_iff_eq.mpr (selected.1.trans (congrArg some same)),next⟩

def col (k : Nat) := k * 1152921504606846976 + volume (plan k)
def bill (vs : Stages) (j : Nat) (p : Nat × Nat) : Coupling.Slot Outcome :=
  ⟨col p.1,p.2,play j 0 vs⟩

def payable (vs : Stages) (a j : Nat) (p : Nat × Nat) : Bool :=
  let k := p.1
  let sz := volume (plan k)
  let d := scale j Blocks.Slot.den vs * sz
  (key (col k) == k) && (wt (col k) == sz) && (size (plan k) == 8) &&
    aligned j 0 vs (plan k) && decide (0 < d) &&
    decide (a * common * scale j Blocks.Slot.num vs ≤ p.2 * (common / sz) * d)

theorem billSound {vs a j p} (ok : Listed vs) (h : payable vs a j p = true) :
    Coupling.Marginal (samples vs) a (bill vs j p) ∧
    (∀ z ∈ samples vs, play j 0 vs z ∈ allEdges) ∧
    (∀ F, Coupling.charge F (bill vs j p) = p.2 * rate (holes F) p.1) := by
  simp only [payable,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨keyed,wtEq⟩,sz⟩,align⟩,pos⟩,le⟩ := h
  refine ⟨Blocks.product_marginal ?_ ?_,?_,?_⟩
  · intro z hz
    simp only [bill,keyed,bucket]
    exact support ok align hz
  · intro e he
    simp only [bill,keyed,bucket] at he
    obtain ⟨us,inp,n,d,hit⟩ := decode ok align he
    exact ⟨us,inp,d.symm ▸ pos,hit,by rw [n,d]; simpa only [bill,wtEq,common] using le⟩
  · intro z hz
    obtain ⟨sub,eq⟩ := realize_mem (support ok align hz)
    rw [sites_plan] at sub
    exact (mem_picks _ _ _).mpr ⟨sub,eq.trans sz⟩
  · intro F
    simp only [Coupling.charge,bill,wtEq,keyed,rate,bucket,realize_length,common,Nat.mul_assoc]

end EMC.U.Dispatch
#print axioms EMC.U.Dispatch.billSound
