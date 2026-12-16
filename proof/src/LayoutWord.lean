import OneMap

/-! A profile is a path through eleven blocks. The children at a node
are ordered by the number of selected points in the current block.
Offsets count the number of leaves in the preceding children. -/
namespace EMC.U.Projection.Concrete.Blocks
open Sampling
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

structure Lane where
  width : Nat
  coin : Nat
  sizes : List Nat
  offsets : List (List Nat)
def digits (b : Lane) (n : Nat) := List.range (min b.width n + 1)
def codes : List Lane → Nat → List Nat
  | [], n => if n = 0 then [0] else []
  | b::bs,n => (digits b n).flatMap fun i =>
      (codes bs (n-i)).map fun k => i * b.coin + k

def size : List Lane → Nat → Nat
  | [], n => if n = 0 then 1 else 0
  | b::_, n => b.sizes.getD n 0
def skip (b : Lane) (n i : Nat) := (b.offsets.getD n []).getD i 0
def checked : List Lane → Bool
  | [] => true
  | b::bs => checked bs && (List.range 9).all fun n =>
    size (b::bs) n == total (digits b n) (fun i => size bs (n-i)) &&
    (digits b n).all fun i => skip b n i == total (List.range i) (fun j => size bs (n-j))

theorem length_sum {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = total xs (fun x => (f x).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,ih,total]

theorem size_ok {bs : List Lane} (h : checked bs = true) {n : Nat} (hn : n ≤ 8) :
    (codes bs n).length = size bs n := by
  induction bs generalizing n with
  | nil => cases n <;> rfl
  | cons b bs ih =>
    obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp h
    have e := (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp hc n (List.mem_range.mpr (by omega)))).1
    rw [codes,length_sum,eq_of_beq e]
    apply Sampling.congr
    intro i _
    rw [List.length_map,ih hb (by omega)]

def Located (price : Nat → Nat) (ks : List Nat) (d : Nat) : Prop :=
  ∀ i k, ks[i]? = some k → price k = 1 <<< (64*(i+d))

theorem child {b : Lane} {bs : List Lane} {n i d : Nat} {price : Nat → Nat}
    (v : checked (b::bs) = true) (hn : n ≤ 8) (hi : i ∈ digits b n)
    (h : Located price (codes (b::bs) n) d) :
    Located (fun x => price (i*b.coin+x)) (codes bs (n-i)) (skip b n i + d) := by
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp v
  have cert := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hc n (List.mem_range.mpr (by omega)))).2
  let row := fun j => (codes bs (n-j)).map fun k => j*b.coin+k
  let pre := (List.range i).flatMap row
  have len : pre.length = skip b n i := by
    rw [eq_of_beq (List.all_eq_true.mp cert i hi)]
    unfold pre
    rw [length_sum]
    apply Sampling.congr
    intro j _
    rw [show row j = _ from rfl, List.length_map, size_ok hb (by omega)]
  have split : ∃ tail, codes (b::bs) n = pre ++ (row i ++ tail) := by
    have li := List.mem_range.mp hi
    let m := min b.width n + 1 - (i+1)
    have e : digits b n = List.range (i+1) ++ (List.range m).map (fun x => (i+1)+x) := by
      rw [← List.range_add,show i+1+m = min b.width n + 1 by unfold m;omega];rfl
    rw [codes,e,List.range_succ,List.flatMap_append,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨tail,e⟩ := split
  intro j k hj
  have lt : j < (row i).length := by
    simp only [row,List.length_map]
    exact (List.getElem?_eq_some_iff.mp hj).choose
  have atKey : (codes (b::bs) n)[pre.length+j]? = some (i*b.coin+k) := by
    rw [e,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left lt]
    simp only [row,List.getElem?_map,hj,Option.map_some]
  have result := h _ _ atKey
  rw [show pre.length+j+d = j+(skip b n i+d) by omega] at result
  exact result
end EMC.U.Projection.Concrete.Blocks
