import ProfileFlow

/-! Multiply the projected inequalities by integers. Balance adjacent
profiles using monotonicity and pay every remaining positive coefficient
at the full profile density. -/
namespace Erdos1020.Block
open Four Finset
variable {n k r m b : ℕ} {F : Family n} {C : Blocks n k}
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

def checkSites (C : Blocks n k) (s : Sites n) : Bool :=
  decide (s.reserved.card = 4 ∧ s.x ≠ s.y ∧ s.x ≠ s.w ∧ s.y ≠ s.w ∧
    s.marks ⊆ s.pool ∧ C s.a < C s.z ∧ C s.b < C s.z ∧ C s.c < C s.z)

theorem legal {s : Sites n} (h : checkSites C s = true) : s.Good C := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := of_decide_eq_true h
  exact ⟨a,b,c,d,e,f,g,h⟩

abbrev Packet (n : ℕ) := List (ℕ × Sites n)
def valid (C : Blocks n k) (R : Packet n) := R.all (fun e => checkSites C e.2)
def price (R : Packet n) := (R.map Prod.fst).sum
def coeff (C : Blocks n k) (R : Packet n) (p : Profile k) :=
  (R.map fun e => e.1 * e.2.row C p).sum

theorem collected (ordered : Monotone C) (G : Game F (r+2)) (sz : n-4 = m)
    (lower : Claim m (r+1) b) {R : Packet n} (good : valid C R = true) :
    ∑ p ∈ plans k (r+2), coeff C R p * count C F p ≤
      (group C).card * (price R * b) := by
  induction R with
  | nil => simp [coeff,price]
  | cons e R ih =>
    obtain ⟨s,h⟩ := (show checkSites C e.2 = true ∧ valid C R = true by
      simpa only [valid,List.all_cons,Bool.and_eq_true] using good)
    have g := legal s
    have cap := e.2.average ordered g G sz lower
    rw [e.2.profile_sum C g] at cap
    have c (p) : coeff C (e::R) p = e.1 * e.2.row C p + coeff C R p := by simp [coeff]
    have w : price (e::R) = e.1 + price R := by simp [price]
    simp_rw [c,Nat.add_mul,Nat.mul_assoc]
    rw [sum_add_distrib,← mul_sum,w]
    apply (Nat.add_le_add (Nat.mul_le_mul_left e.1 cap) (ih h)).trans
    apply le_of_eq
    ring

def excess (D : Blocks n (k+1)) (R : Packet n) (w : Flow k) (scale : ℕ)
    (p : Profile (k+1)) :=
  scale * volume (prof D univ) p + incoming (prof D univ) w p -
    (coeff D R p + outgoing (prof D univ) w p)

def totalExcess (D : Blocks n (k+1)) (R : Packet n) (w : Flow k) (scale r : ℕ) :=
  ∑ p ∈ plans (k+1) r, excess D R w scale p

theorem projection {D : Blocks n (k+1)} (ordered : Monotone D)
    (G : Game F (r+2)) (sz : n-4 = m) (lower : Claim m (r+1) b)
    {R : Packet n} (good : valid D R = true) (w : Flow k) (scale : ℕ) :
    scale * F.card ≤ price R * b + totalExcess D R w scale (r+2) := by
  let s := prof D univ
  let x := count D F
  let M := (group D).card
  let T := plans (k+1) (r+2)
  have each (p : Profile (k+1)) :
      scale * (volume s p * x p) + incoming s w p * x p ≤
        coeff D R p * x p + outgoing s w p * x p + excess D R w scale p * M := by
    have e : scale * volume s p + incoming s w p ≤
        coeff D R p + outgoing s w p + excess D R w scale p := by
      change scale * volume s p + incoming s w p ≤ coeff D R p + outgoing s w p +
        (scale * volume s p + incoming s w p - (coeff D R p + outgoing s w p))
      omega
    have z := Nat.mul_le_mul_right (x p) e
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc] at z
    exact z.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (bounded D F p)) _)
  have lim := sum_le_sum (s:=T) fun p _ => each p
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul] at lim
  have full : ∑ p ∈ T, volume s p * x p = M * F.card := total_count D G.uniform
  rw [full] at lim
  have ord : ∑ p ∈ T, outgoing s w p * x p ≤ ∑ p ∈ T, incoming s w p * x p :=
    compare_all ordered G w
  have proj : ∑ p ∈ T, coeff D R p * x p ≤ M * (price R * b) :=
    collected ordered G sz lower good
  apply Nat.le_of_mul_le_mul_left _ (group_pos D)
  change M * (scale * F.card) ≤
    M * (price R * b + ∑ p ∈ T, excess D R w scale p)
  rw [← Nat.mul_assoc,Nat.mul_comm M scale,Nat.mul_assoc,Nat.mul_add,
    Nat.mul_comm M (∑ p ∈ T, excess D R w scale p)]
  omega

end Erdos1020.Block
#print axioms Erdos1020.Block.projection
