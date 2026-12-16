import Milestone

/-! A lossless integer encoding of a list of profile counts. Linearity
holds for every signed value. Recovery of a coordinate requires separate
bounds on the two sides, which are checked before using the encoding. -/
namespace EMC.U.Projection.Concrete
open Pricing
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
variable {α β : Type}

def radix : Int := 18446744073709551616
def place (j : Nat) : Int := ((1:Nat) <<< (64*j) : Nat)
theorem place_eq (j : Nat) : place j = radix ^ j := by
  rw [place,Nat.shiftLeft_eq,Nat.one_mul,Nat.pow_mul,Int.natCast_pow]
  rfl

def encode : List α → (α → Int) → Int
  | [],_ => 0
  | k::ks,f => f k + radix * encode ks f
def byPages : List (List α) → (α → Int) → Int
  | [],_ => 0
  | p::ps,f => encode p f + place p.length * byPages ps f

theorem encode_append (xs ys : List α) (f : α → Int) :
    encode (xs ++ ys) f = encode xs f + place xs.length * encode ys f := by
  induction xs with
  | nil => simp [encode,place_eq]
  | cons a xs ih =>
    rw [List.cons_append,encode,ih,encode,Int.mul_add,← Int.add_assoc,
      List.length_cons,place_eq,place_eq,Int.pow_succ,Int.mul_comm _ radix,Int.mul_assoc]

theorem pages_eq (ps : List (List α)) (f : α → Int) : byPages ps f = encode ps.flatten f := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [byPages,ih,List.flatten_cons,encode_append]

theorem encode_map (xs : List α) (u : α → β) (f : β → Int) :
    encode (xs.map u) f = encode xs (fun x => f (u x)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,encode,ih,encode]

theorem encode_add (xs : List α) (f g : α → Int) :
    encode xs (fun k => f k + g k) = encode xs f + encode xs g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [encode,ih,Int.mul_add,encode,encode]
    omega

theorem encode_mul (xs : List α) (a : Int) (f : α → Int) :
    encode xs (fun k => a * f k) = a * encode xs f := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    rw [encode,ih,encode,Int.mul_add,← Int.mul_assoc,Int.mul_comm radix,Int.mul_assoc]

theorem encode_sum (xs : List α) (rows : List β) (f : β → α → Int) :
    encode xs (fun k => Z rows (fun x => f x k)) = Z rows (fun x => encode xs (f x)) := by
  induction rows with
  | nil =>
    change encode xs (fun _ => 0) = 0
    induction xs <;> simp_all [encode]
  | cons x rows ih => simp only [Z,encode_add,ih]

theorem recover (xs : List α) {f g : α → Int}
    (a : ∀ i ∈ xs, 0 ≤ f i ∧ f i < radix) (b : ∀ i ∈ xs, 0 ≤ g i ∧ g i < radix)
    (e : encode xs f = encode xs g) : ∀ i ∈ xs, f i = g i := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have u := a x (by simp)
    have v := b x (by simp)
    rw [encode,encode] at e
    have low := congrArg (· % radix) e
    simp only [Int.add_mul_emod_self_left,Int.emod_eq_of_lt u.1 u.2,Int.emod_eq_of_lt v.1 v.2] at low
    rw [low] at e
    have tail := Int.eq_of_mul_eq_mul_left (by decide : radix ≠ 0) (Int.add_left_cancel e)
    intro k hk
    rcases List.mem_cons.mp hk with rfl | mem
    · exact low
    · exact ih (fun i hi => a i (List.mem_cons_of_mem _ hi))
        (fun i hi => b i (List.mem_cons_of_mem _ hi)) tail k mem

def delta (k : Nat) (v : Int) (i : Nat) := if i = k then v else 0
theorem empty_digit {xs : List Nat} {k : Nat} (h : k ∉ xs) (v : Int) :
    encode xs (delta k v) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons,not_or] at h
    rw [encode,ih h.2,Int.mul_zero,Int.add_zero,delta,ite_eq_right (Ne.symm h.1)]

theorem single_digit {xs : List Nat} (nd : xs.Nodup) {k j : Nat} (atKey : xs[j]? = some k)
    (v : Int) : encode xs (delta k v) = place j * v := by
  induction xs generalizing j with
  | nil => simp at atKey
  | cons x xs ih =>
    obtain ⟨nm,tail⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atKey
      subst k
      rw [encode,empty_digit nm,place_eq,Int.pow_zero,Int.one_mul,Int.mul_zero,Int.add_zero]
      exact ite_eq_left rfl
    | succ j =>
      rw [List.getElem?_cons_succ] at atKey
      have ne : x ≠ k := fun e => nm (e.symm ▸ List.mem_of_getElem? atKey)
      rw [encode,ih tail atKey,delta,ite_eq_right ne,Int.zero_add,place_eq,place_eq,
        Int.pow_succ,Int.mul_comm _ radix,Int.mul_assoc]

def lookup : List (List α) → Nat → Option α
  | [],_ => none
  | p::ps,j => if j < p.length then p[j]? else lookup ps (j-p.length)
theorem lookup_eq (ps : List (List α)) (j : Nat) : lookup ps j = ps.flatten[j]? := by
  induction ps generalizing j with
  | nil => simp [lookup]
  | cons p ps ih =>
    rw [lookup,List.flatten_cons]
    split
    · exact (List.getElem?_append_left (by assumption)).symm
    · rw [List.getElem?_append_right (by omega),ih]
end EMC.U.Projection.Concrete
