import BlockData
import Couplings
import Variance
namespace EMC.U.Blocks
open Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
/-! Product couplings. A target records the local subset forced by a
particular physical output in one charged slot. Slot order may differ
between local tables. The local sample is drawn jointly for all slots. -/
structure Target where
  v : Table
  j : Nat
  s : Slot
  x : Pick
  listed : v ∈ catalogue
  slot : (s,j) ∈ v.slots.zipIdx
  choice : x ∈ domain v.b s

def den (u : Target) := u.s.den * (domain u.v.b u.s).length
def num (u : Target) := u.s.num
def inputs (us : List Target) := us.map (fun u => u.v.sample)
def accepts : List Target → List Draw → Bool
  | [], [] => true
  | u::us, x::xs => x[u.j]? == some u.x && accepts us xs
  | _, _ => false
def hit (us : List Target) := ((Var.grid (inputs us)).filter (accepts us)).length

theorem hit_cons (u : Target) (us : List Target) :
    hit (u::us) = freq u.v u.j u.x * hit us := by
  let f := fun x : Draw => x[u.j]? == some u.x
  change (((Var.grid (u.v.sample :: inputs us)).filter (accepts (u::us))).length) = _
  rw [Var.grid,List.filter_flatMap,Draw.length_flat]
  have change' : ∀ x ∈ u.v.sample,
      (((Var.grid (inputs us)).map (x :: ·)).filter (accepts (u::us))).length =
        if f x then hit us else 0 := by
    intro x _
    rw [List.filter_map,List.length_map]
    cases h : f x <;> simp only [Function.comp_def,accepts,show (x[u.j]? == some u.x) = _ from h,
      Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte,hit] <;> simp
  rw [Sampling.congr u.v.sample change',← restricted u.v.sample f (fun _ => hit us),const]
  rfl

theorem grid_size {α : Type} (x : List α) (xs : List (List α)) :
    (Var.grid (x::xs)).length = x.length * (Var.grid xs).length := by
  simp only [Var.grid,Draw.length_flat,List.length_map,const]

theorem product_bound (us : List Target) :
    hit us * (us.map den).prod ≤ (us.map num).prod * (Var.grid (inputs us)).length := by
  induction us with
  | nil => decide +kernel
  | cons u us ih =>
    have h := ((all_local u.v u.listed).margins (u.s,u.j) u.slot).2.2.2 u.x u.choice
    change freq u.v u.j u.x * u.s.den * (domain u.v.b u.s).length ≤ num u * u.v.sample.length at h
    rw [Nat.mul_assoc] at h
    rw [hit_cons,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      show inputs (u::us) = u.v.sample :: inputs us by rfl,grid_size]
    change freq u.v u.j u.x * den u ≤ num u * u.v.sample.length at h
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul h ih

def samples (vs : List Table) := Var.grid (vs.map Table.sample)

theorem sample_pos {vs : List Table} (ok : ∀ v ∈ vs, v ∈ catalogue) :
    0 < (samples vs).length := by
  induction vs with
  | nil => decide +kernel
  | cons v vs ih =>
    rw [samples,List.map_cons,grid_size]
    exact Nat.mul_pos (all_local v (ok v (by simp))).pos (ih fun u hu => ok u (by simp [hu]))

/-- After multiplying local inflation factors, round the global coefficient
upward. Decoding only needs to be a necessary condition for a hit. -/
theorem product_marginal {vs : List Table} {a : Nat} {s : Coupling.Slot (List Draw)}
    (sub : ∀ z ∈ samples vs, s.draw z ∈ bucket (key s.col))
    (decode : ∀ e ∈ bucket (key s.col), ∃ us : List Target,
      inputs us = vs.map Table.sample ∧ 0 < (us.map den).prod ∧
      (∀ z ∈ samples vs, s.draw z = e → accepts us z = true) ∧
      a * 2654208 * (us.map num).prod ≤ (s.coef * (2654208 / wt s.col)) * (us.map den).prod) :
    Coupling.Marginal (samples vs) a s := by
  refine ⟨sub,?_⟩
  intro e he
  obtain ⟨us,eq,pos,necessary,round⟩ := decode e he
  have sm : Var.grid (inputs us) = samples vs := congrArg Var.grid eq
  have le : Coupling.multiplicity (samples vs) s.draw e ≤ hit us := by
    rw [hit,sm,Coupling.multiplicity,← Sampling.count,← Sampling.count]
    apply mono
    intro z hz
    by_cases h : s.draw z = e
    · simp [h,necessary z hz h]
    · simp [h]
  have h := product_bound us
  rw [sm] at h
  have h' := Nat.le_trans (Nat.mul_le_mul_right _ le) h
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc (a*2654208)]
  apply Nat.le_trans (Nat.mul_le_mul_left _ h')
  rw [← Nat.mul_assoc,Nat.mul_comm _ (samples vs).length,Nat.mul_assoc]
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (samples vs).length round

/-- Slack flows from left to right. Full block usage can be computed
locally, with no reference to a later block. -/
def Chain : Nat → List Table → Prop
  | _, [] => True
  | h, v::vs => v ∈ catalogue ∧ v.slack ≤ h ∧
    ∀ x ∈ v.sample, Chain (h+v.b-used v.slots x v.b) vs

def load : List Table → List Draw → Nat → Nat
  | v::vs, x::xs, t => if t ≤ v.b then used v.slots x t
    else used v.slots x v.b + load vs xs (t-v.b)
  | _, _, _ => 0

theorem service {h : Nat} {vs : List Table} {xs : List Draw}
    (chain : Chain h vs) (mem : xs ∈ samples vs) (t : Nat) :
    load vs xs t ≤ h+t := by
  induction vs generalizing h xs t with
  | nil => simp [load]
  | cons v vs ih =>
    rw [samples,List.map_cons,Var.grid] at mem
    obtain ⟨x,hx,m⟩ := List.mem_flatMap.mp mem
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp m
    rw [Chain] at chain
    obtain ⟨listed,le,next⟩ := chain
    have d := (all_local v listed).deadlines x hx
    rw [load]
    split
    · rename_i h'; exact Nat.le_trans (d _ h') (Nat.add_le_add_right le _)
    · have a := d v.b (Nat.le_refl _)
      have b := ih (next x hx) hy (t-v.b)
      omega

theorem passes {h : Nat} {vs : List Table} {xs : List Draw}
    (start : h = 0) (chain : Chain h vs) (mem : xs ∈ samples vs) {a b c d : Edge}
    (counts : ∀ t, Deadline.cnt t a + Deadline.cnt t b + Deadline.cnt t c + Deadline.cnt t d =
      load vs xs (Deadline.cnt t points)) : Deadline.Fits a b c d := by
  intro t
  rw [counts]
  simpa only [start,Nat.zero_add] using service chain mem (Deadline.cnt t points)

end EMC.U.Blocks
#print axioms EMC.U.Blocks.product_bound
#print axioms EMC.U.Blocks.product_marginal
#print axioms EMC.U.Blocks.passes
#check EMC.U.Blocks.product_marginal
