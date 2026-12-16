import Erdos1020
/-! Exhaustive two-block shadow bounds. The kernel enumerator uses masks.
Its soundness theorem quantifies over Boolean predicates on actual pairs
of subsets. There is no assumption that a producer listed all ideals. -/
namespace EMC.U.Shadows
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {α β : Type}

def push (n : Nat) (b : Bool) := (n <<< 1) ||| b.toNat
def mask : List α → (α → Bool) → Nat
  | [], _ => 0
  | x :: xs, f => push (mask xs f) (f x)

theorem push_test (n : Nat) (b : Bool) (i : Nat) :
    (push n b).testBit (i+1) = n.testBit i := by
  cases b <;> simp [push,Nat.testBit_shiftLeft]
  rw [Nat.testBit_succ]
  simp

theorem push_first (n : Nat) (b : Bool) : (push n b).testBit 0 = b := by
  rw [push,Nat.testBit_or,Nat.testBit_shiftLeft]
  cases b <;> simp

theorem mask_union (xs : List α) (f g : α → Bool) :
    mask xs f ||| mask xs g = mask xs (fun x => f x || g x) := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    rw [mask,mask,mask,← ih]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => rw [Nat.testBit_or,push_first,push_first,push_first]
    | succ i => rw [Nat.testBit_or,push_test,push_test,push_test,Nat.testBit_or]

theorem mask_inc (xs : List α) (f g : α → Bool)
    (h : ∀ x ∈ xs, f x = true → g x = true) : mask xs f &&& mask xs g = mask xs f := by
  induction xs with
  | nil => simp [mask]
  | cons x xs ih =>
    have e := ih (fun y hy => h y (by simp [hy]))
    rw [mask,mask]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_and,push_first,push_first]
      cases hf : f x
      · rfl
      · rw [h x (by simp) hf]; rfl
    | succ i =>
      rw [Nat.testBit_and,push_test,push_test,← Nat.testBit_and,e]

def pop : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, n => n % 2 + pop m (n/2)

theorem pop_mask (xs : List α) (f : α → Bool) :
    pop xs.length (mask xs f) = (xs.filter f).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,mask,pop,push,← Nat.shiftLeft_add_eq_or_of_lt
        (by cases f x <;> decide : (f x).toNat < 2^1), Nat.shiftLeft_eq]
    have hi : (f x).toNat < 2 := by cases f x <;> decide
    rw [show (mask xs f * 2^1 + (f x).toNat) % 2 = (f x).toNat by omega,
        show (mask xs f * 2^1 + (f x).toNat) / 2 = mask xs f by omega,ih]
    rw [List.filter_cons]
    cases f x <;> simp [Nat.add_comm]

theorem mask_zero (xs : List α) : mask xs (fun _ => false) = 0 := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [mask,ih]; rfl

/-- Only predecessors already visited can prune a branch. -/
def graph (prev : α → α → Bool) (sh : α → β → Bool) (B : List β) :
    List α → List α → List (Nat × Nat)
  | _, [] => []
  | seen, x::xs => (mask seen (fun y => prev y x), mask B (sh x)) ::
      graph prev sh B (x :: seen) xs

def inequality (a N M n m : Nat) : Bool :=
  decide (16*n*(N-n)*M + a*N*((N-n)*M) ≤ a*N*(m*N))

def visit (a N M : Nat) : List (Nat × Nat) → Nat → Nat → Nat → Bool
  | [], _, forced, n => inequality a N M n (pop M forced)
  | (preds,sh)::rs, seen, forced, n =>
    visit a N M rs (push seen false) (forced ||| sh) n &&
      (if (preds &&& seen) = preds then visit a N M rs (push seen true) forced (n+1)
       else true)

def passes (A : List α) (B : List β) (prev : α → α → Bool) (sh : α → β → Bool)
    (a : Nat) : Bool :=
  visit a A.length B.length (graph prev sh B [] A) 0 0 0

def Down (A : List α) (prev : α → α → Bool) (f : α → Bool) :=
  ∀ x ∈ A, ∀ y ∈ A, prev y x = true → f x = true → f y = true

def Forces (A : List α) (B : List β) (sh : α → β → Bool) (f : α → Bool) (g : β → Bool) :=
  ∀ x ∈ A, ∀ y ∈ B, f x = false → sh x y = true → g y = true

theorem visit_sound {A : List α} {B : List β} {prev : α → α → Bool}
    {sh : α → β → Bool} {f : α → Bool} {g : β → Bool} {a : Nat}
    (down : Down A prev f) (force : Forces A B sh f g)
    (xs seen : List α) (forced : β → Bool) (n : Nat)
    (hx : xs ⊆ A) (hs : seen ⊆ A) (hf : ∀ y ∈ B, forced y = true → g y = true)
    (ok : visit a A.length B.length (graph prev sh B seen xs)
      (mask seen f) (mask B forced) n = true) :
    inequality a A.length B.length (n + (xs.filter f).length) (B.filter g).length = true := by
  induction xs generalizing seen forced n with
  | nil =>
    simp only [graph,visit,pop_mask,inequality,decide_eq_true_eq] at ok
    simp only [List.filter_nil,List.length_nil,Nat.add_zero,inequality]
    apply decide_eq_true
    exact Nat.le_trans ok (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (compare_filters B forced g hf).1))
  | cons x xs ih =>
    have xA := hx (by simp : x ∈ x::xs)
    have rest : xs ⊆ A := fun y hy => hx (by simp [hy])
    have incl : x::seen ⊆ A := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · exact xA
      · exact hs m
    rw [graph,visit,Bool.and_eq_true] at ok
    rw [List.filter_cons]
    cases h : f x with
    | false =>
      have inc : ∀ y ∈ B, (forced y || sh x y) = true → g y = true := by
        intro y hy k
        exact (Bool.or_eq_true _ _ |>.mp k).elim (hf y hy) (force x xA y hy h)
      have good := ok.1
      rw [mask_union] at good
      exact ih (x::seen) (fun y => forced y || sh x y) n rest incl inc
        (by rw [mask,h];exact good)
    | true =>
      have cp := mask_inc seen (fun y => prev y x) f
        (fun y hy e => down x xA y (hs hy) e h)
      have good := ok.2
      simp only [cp,↓reduceIte] at good
      have use := ih (x::seen) forced (n+1) rest incl hf (by rw [mask,h];exact good)
      simpa only [Bool.true_eq,↓reduceIte,List.length_cons, Nat.add_right_comm,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using use

theorem sound {A : List α} {B : List β} {prev : α → α → Bool}
    {sh : α → β → Bool} {f : α → Bool} {g : β → Bool} {a : Nat}
    (ok : passes A B prev sh a = true) (down : Down A prev f) (force : Forces A B sh f g) :
    let N := A.length
    let M := B.length
    let n := (A.filter f).length
    let m := (B.filter g).length
    16*n*(N-n)*M + a*N*((N-n)*M) ≤ a*N*(m*N) := by
  have v := visit_sound down force A [] (fun _ => false) 0 (by exact fun _ h => h)
    (by simp) (by simp) (by rw [mask_zero]; exact ok)
  simpa only [Nat.zero_add,inequality,decide_eq_true_eq] using v
end EMC.U.Shadows
#print axioms EMC.U.Shadows.sound
