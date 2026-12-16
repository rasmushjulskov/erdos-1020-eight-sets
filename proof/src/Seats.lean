import Tally
/-! One shared draw per block. A repeated position uses that same
draw at every copy, but only one charge is made for missing it. -/
namespace EMC.U.Dispatch
open Blocks Sampling
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

abbrev Stages := List Blocks.Table
abbrev Outcome := List Blocks.Draw
def Listed (vs : Stages) := ∀ v ∈ vs, v ∈ catalogue
def takeAt (x : Blocks.Draw) (j : Nat) : Pick := x[j]?.getD []
def place (o i : Nat) : Point := ⟨(o+i)%33, Nat.mod_lt _ (by decide)⟩
def play (j : Nat) : Nat → Stages → Outcome → Edge
  | o, v::vs, x::xs => (takeAt x j).map (place o) ++ play j (o+v.b) vs xs
  | _, _, _ => []

theorem splitSample {v : Blocks.Table} {vs : Stages} {z : Outcome}
    (m : z ∈ samples (v::vs)) :
    ∃ x ∈ v.sample, ∃ xs ∈ samples vs, z = x::xs := by
  rw [samples,List.map_cons,Var.grid] at m
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp m
  obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp h
  exact ⟨x,hx,xs,hxs,rfl⟩

theorem slotGood {v : Blocks.Table} (g : Good v) {j : Nat} {s : Blocks.Slot}
    (idx : v.slots[j]? = some s) {x : Blocks.Draw} (hx : x ∈ v.sample) :
    x[j]? = some (takeAt x j) ∧ takeAt x j ∈ domain v.b s ∧
      takeAt x j ∈ picks (List.range v.b) s.size := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp idx
  have n := g.length x hx
  have hj : j < (v.slots.zip x).length := by simp [n,h]
  have e := g.choices x hx _ (List.getElem_mem hj)
  rw [List.getElem_zip] at e
  have w := List.getElem?_eq_getElem (show j < x.length by omega)
  simpa only [takeAt,w,Option.getD_some,true_and] using And.intro (Eq.refl (some x[j])) e

theorem localSmall {b k : Nat} {p : Pick} (hp : p ∈ picks (List.range b) k)
    (i : Nat) (hi : i ∈ p) : i < b :=
  List.mem_range.mp (((mem_picks _ _ _).mp hp).1.subset hi)

theorem readBack {b o k : Nat} {x y : Pick} (no : o+b ≤ 33)
    (hx : x ∈ picks (List.range b) k) (hy : y ∈ picks (List.range b) k)
    (eq : x.map (place o) = y.map (place o)) : x = y := by
  have aux {p : Pick} (hp : p ∈ picks (List.range b) k) :
      (p.map (place o)).map (fun i => i.val-o) = p := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i hi
    have := localSmall hp i hi
    change (o+i)%33-o = i
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [← aux hx,eq,aux hy]

def seats : List Nat → List Nat
  | [] => []
  | m::ms => List.replicate m 0 ++ (seats ms).map Nat.succ

def demand (ms : List Nat) (x : Blocks.Draw) (t : Nat) :=
  total (seats ms) (fun j => occ (takeAt x j) t)

theorem used_eq {s : List Blocks.Slot} {x : Blocks.Draw} (len : x.length = s.length) (t) :
    demand (s.map Blocks.Slot.copies) x t = used s x t := by
  induction s generalizing x with
  | nil => cases x <;> simp_all [demand,seats,used,total]
  | cons a s ih =>
    cases x with
    | nil => simp at len
    | cons y x =>
      have e (m : Nat) (f : Nat → Nat) : total (List.replicate m 0) f = m * f 0 := by
        induction m with
        | zero => simp [total]
        | succ m hm => rw [List.replicate_succ,total,hm,Nat.succ_mul,Nat.add_comm]
      rw [demand,List.map_cons,seats,Witness.total_append,e,Witness.total_map,used,
        List.zip_cons_cons,total]
      exact congrArg (a.copies * occ y t + ·) (ih (Nat.succ.inj len))

def quota (v : Blocks.Table) :=
  total v.slots (fun s => s.copies * s.size)

theorem full {v : Blocks.Table} {x : Blocks.Draw} (ok : Good v) (hx : x ∈ v.sample)
    {t : Nat} (le : v.b ≤ t) : used v.slots x t = quota v := by
  have all := ok.choices x hx
  have len := ok.length x hx
  unfold used quota
  have aux (ss : List Blocks.Slot) (z : Blocks.Draw) (sz : z.length = ss.length)
      (hp : ∀ p ∈ ss.zip z, p.2 ∈ picks (List.range v.b) p.1.size) :
      total (ss.zip z) (fun p => p.1.copies * occ p.2 t) =
        total ss (fun s => s.copies * s.size) := by
    induction ss generalizing z with
    | nil => simp [total]
    | cons s ss ih =>
      cases z with
      | nil => simp at sz
      | cons a z =>
        have ha : a ∈ picks (List.range v.b) s.size := hp (s,a) (by simp)
        have eq : occ a t = s.size := by
          unfold occ
          rw [List.filter_eq_self.mpr (fun i hi => decide_eq_true (Nat.lt_of_lt_of_le
            (localSmall ha i hi) le))]
          exact ((mem_picks _ _ _).mp ha).2
        rw [List.zip_cons_cons,total,total]
        rw [ih z (Nat.succ.inj sz) (fun p h => hp p (by simp [h]))]
        exact congrArg (fun q => s.copies * q + _) eq
  exact aux _ _ len (fun p h => (all p h).2)

def ready (ms : List Nat) : Nat → Nat → Stages → Bool
  | _, _, [] => true
  | o, h, v::vs =>
    (v.slots.map Blocks.Slot.copies == ms) && decide (o+v.b ≤ 33) &&
    decide (v.slack ≤ h) && ready ms (o+v.b) (h+v.b-quota v) vs

theorem due {v : Blocks.Table} (ok : Good v) {x : Blocks.Draw} (hx : x ∈ v.sample)
    {o : Nat} (safe : o+v.b ≤ 33) (t j : Nat) :
    Deadline.cnt t ((takeAt x j).map (place o)) = occ (takeAt x j) (t-o) := by
  have below : ∀ i ∈ takeAt x j, i < v.b := by
    cases idx : v.slots[j]? with
    | none =>
      have len := ok.length x hx
      have h := List.getElem?_eq_none_iff.mp idx
      simp [takeAt,List.getElem?_eq_none (show x.length ≤ j by omega)]
    | some s => exact localSmall (slotGood ok idx hx).2.2
  rw [Deadline.cnt,List.filter_map,List.length_map,occ]
  apply congrArg List.length
  apply List.filter_congr
  intro i hi
  have := below i hi
  change decide ((o+i)%33 < t) = decide (i < t-o)
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [decide_eq_decide]
  omega

theorem beforeStart {ms o h vs z t} (ok : Listed vs) (r : ready ms o h vs = true)
    (hz : z ∈ samples vs) (sm : t ≤ o) (j : Nat) :
    Deadline.cnt t (play j o vs z) = 0 := by
  induction vs generalizing o h z with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨x,hx,xs,hxs,rfl⟩ := splitSample hz
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
    have g := all_local v (ok v (by simp))
    have tail := ih (fun w hw => ok w (by simp [hw])) r.2 hxs (by omega)
    rw [play,Deadline.cnt,List.filter_append,List.length_append]
    change Deadline.cnt t _ + Deadline.cnt t _ = 0
    rw [due g hx r.1.1.2,tail]
    simp [occ,Nat.sub_eq_zero_of_le sm]

theorem schedule {ms o h vs z} (ok : Listed vs) (r : ready ms o h vs = true)
    (hz : z ∈ samples vs) (t : Nat) :
    total (seats ms) (fun j => Deadline.cnt t (play j o vs z)) ≤ h + (t-o) := by
  induction vs generalizing o h z with
  | nil =>
    simp only [play,Deadline.cnt,List.filter_nil,List.length_nil,Sampling.const,
      Nat.mul_zero,Nat.zero_le]
  | cons v vs ih =>
    obtain ⟨x,hx,xs,hxs,rfl⟩ := splitSample hz
    simp only [ready,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at r
    obtain ⟨⟨⟨rfl,safe⟩,le⟩,tail⟩ := r
    have g := all_local v (ok v (by simp))
    have step := ih (fun w hw => ok w (by simp [hw])) tail hxs
    have eq (j : Nat) : Deadline.cnt t (play j o (v::vs) (x::xs)) =
        occ (takeAt x j) (t-o) + Deadline.cnt t (play j (o+v.b) vs xs) := by
      rw [play,← due g hx safe]
      simp only [Deadline.cnt,List.filter_append,List.length_append]
    simp only [eq,Sampling.add]
    rw [← show demand (v.slots.map Blocks.Slot.copies) x (t-o) =
      total (seats (v.slots.map Blocks.Slot.copies)) (fun j => occ (takeAt x j) (t-o)) from rfl,
      used_eq (g.length _ hx)]
    by_cases sm : t-o ≤ v.b
    · have zero (j : Nat) : Deadline.cnt t (play j (o+v.b) vs xs) = 0 := by
        exact beforeStart (fun w hw => ok w (by simp [hw])) tail hxs (by omega) j
      simp only [zero,Sampling.const,Nat.mul_zero,Nat.add_zero]
      exact Nat.le_trans (g.deadlines x hx _ sm) (Nat.add_le_add_right le _)
    · rw [full g hx (by omega)]
      have cap := g.deadlines x hx v.b (Nat.le_refl _)
      rw [full g hx (Nat.le_refl _)] at cap
      omega
end EMC.U.Dispatch
