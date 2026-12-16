import Erdos1020
/-! Boolean tensorization by a coordinate path between independent samples.
The directed cut 1 → 0 counts exactly n(N−n) ordered pairs. -/
namespace EMC.U.Var
open Sampling
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {α β : Type}

def cut (a b : Bool) : Nat := if a && !b then 1 else 0
theorem triangle (a b c : Bool) : cut a c ≤ cut a b + cut b c := by
  cases a <;> cases b <;> cases c <;> decide

def count (X : List α) (f : α → Bool) := (X.filter f).length
def spread (X : List α) (f : α → Bool) := count X f * (X.length - count X f)

theorem spread_sum (X : List α) (f : α → Bool) :
    spread X f = total X (fun x => total X (fun y => cut (f x) (f y))) := by
  let k := (X.filter fun y => !(f y)).length
  have eq : X.length - count X f = k := by
    have := complementary X f
    unfold count k
    omega
  have change' : ∀ x ∈ X, total X (fun y => cut (f x) (f y)) =
      (if f x then k else 0) := by
    intro x _
    cases h : f x
    · simp [cut,const]
    · simpa only [cut,Bool.true_and,↓reduceIte] using Sampling.count X (fun y => !(f y))
  rw [spread,eq,Sampling.congr X change',← restricted X f (fun _ => k),const]
  rfl

def grid : List (List α) → List (List α)
  | [] => [[]]
  | X::G => X.flatMap fun x => (grid G).map (x :: ·)

def cost : List (List α) → (List α → Bool) → Nat
  | [], _ => 0
  | X::G, f =>
    (grid G).length * total (grid G) (fun u => spread X (fun x => f (x :: u))) +
    X.length * total X (fun x => cost G (fun u => f (x :: u)))

theorem step (X : List α) (Y : List β) (f : α → β → Bool) :
    total X (fun x => total Y (fun u => total X (fun y => total Y (fun v =>
      cut (f x u) (f y v))))) ≤
    Y.length * total Y (fun u => spread X (fun x => f x u)) +
    X.length * total X (fun x => spread Y (f x)) := by
  have bound := mono X
    (f := fun x => total Y (fun u => total X (fun y => total Y (fun v => cut (f x u) (f y v)))))
    (g := fun x => total Y (fun u => total X (fun y => total Y (fun v =>
      cut (f x u) (f y u) + cut (f y u) (f y v)))))
    (fun x _ => mono Y (fun u _ => mono X (fun y _ => mono Y (fun v _ => triangle _ _ _))))
  apply Nat.le_trans bound
  simp only [add,const,mul,spread_sum]
  rw [interchange X Y (fun x u => total X (fun y => cut (f x u) (f y u))),
      interchange Y X (fun u y => total Y (fun v => cut (f y u) (f y v)))]
  exact Nat.le_refl _

theorem tensor (G : List (List α)) (f : List α → Bool) :
    spread (grid G) f ≤ cost G f := by
  induction G generalizing f with
  | nil => cases h : f [] <;> simp [grid,cost,spread,count,h]
  | cons X G ih =>
    rw [cost,spread_sum,grid]
    simp only [Draw.total_flat,Witness.total_map]
    exact Nat.le_trans (step X (grid G) (fun x u => f (x :: u)))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (mono X (fun x _ => ih _))) _)

/-- Low-leaf linearization with all denominators cleared.
m/N is the missing fraction and h/N is any common lower bound for
m/N and t/S. The numerator h may be scaled to any common denominator. -/
theorem low (m N h t S : Nat) (hm : m ≤ N) (hh : h ≤ m)
    (ht : h*S ≤ t*N) :
    h*S*N ≤ m*(N-m)*S + t*m*N := by
  have a := Nat.mul_le_mul_right (N-m) (Nat.mul_le_mul_right S hh)
  have b := Nat.mul_le_mul_right m ht
  have e : h*S*N = h*S*(N-m) + h*S*m := by
    rw [← Nat.mul_add,Nat.sub_add_cancel hm]
  rw [e,Nat.mul_right_comm m (N-m) S,Nat.mul_right_comm t m N]
  exact Nat.add_le_add a b

/-- Apply the low argument to the complementary indicator. -/
theorem high (m N h t S : Nat) (hm : m ≤ h) (hh : h ≤ N)
    (ht : t*N ≤ h*S) (ts : t ≤ S) :
    t*N*N + (S-t)*m*N ≤ m*(N-m)*S + h*S*N := by
  have lt : (N-h)*S ≤ (S-t)*N := by
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm N S]
    omega
  have b := low (N-m) N (N-h) (S-t) S (by omega) (by omega) lt
  rw [Nat.sub_sub_self (by omega : m ≤ N),Nat.mul_comm (N-m) m] at b
  have eq1 : (N-h)*S*N + h*S*N = S*N*N := by
    rw [← Nat.add_mul,← Nat.add_mul,Nat.sub_add_cancel hh,Nat.mul_comm N S]
  have eq2 : (S-t)*(N-m)*N + (S-t)*m*N + t*N*N = S*N*N := by
    rw [← Nat.add_mul,← Nat.add_mul,← Nat.mul_add,Nat.sub_add_cancel (by omega : m ≤ N),
      ← Nat.add_mul,Nat.sub_add_cancel ts]
  omega

end EMC.U.Var
#print axioms EMC.U.Var.tensor
#print axioms EMC.U.Var.low
#print axioms EMC.U.Var.high
#check EMC.U.Var.tensor
