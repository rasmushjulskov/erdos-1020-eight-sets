import FourBounds

/-! At the critical population the difference between the two proposals
is strictly positive for every rank r ≥ 3. Multiplication by the three
successive denominators leaves the factor r(r−1)(r−2). -/
namespace Erdos1020.FourBounds
open Finset Four Erdos1020Proof
open EMC.U.Projection.Concrete.FromFinset
variable {n r b : ℕ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem critical_identity (hr : 3 ≤ r) :
    (4*r+1).choose r * ((3*r+1)*(3*r)*(3*r-1)) =
      ((4*r-1).choose r + (4*r-2).choose r) * ((3*r+1)*(3*r)*(3*r-1)) +
      (4*r-2).choose r * (r*(r-1)*(r-2)) := by
  let A := (4*r-2).choose r
  let B := (4*r-1).choose r
  let C := (4*r).choose r
  let D := (4*r+1).choose r
  have a : A * (4*r-1) = B * (3*r-1) := by
    have h := Nat.choose_mul_succ_eq (4*r-2) r
    rw [show 4*r-2+1 = 4*r-1 by omega,show 4*r-1-r = 3*r-1 by omega] at h
    exact h
  have b : B * (4*r) = C * (3*r) := by
    have h := Nat.choose_mul_succ_eq (4*r-1) r
    rw [show 4*r-1+1 = 4*r by omega,show 4*r-r = 3*r by omega] at h
    exact h
  have c : C * (4*r+1) = D * (3*r+1) := by
    have h := Nat.choose_mul_succ_eq (4*r) r
    rw [show 4*r+1-r = 3*r+1 by omega] at h
    exact h
  have poly : (4*r-1)*(4*r)*(4*r+1) =
      (4*r-1)*(3*r)*(3*r+1) + (3*r+1)*(3*r)*(3*r-1) + r*(r-1)*(r-2) := by
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le hr
    rw [show 4*r-1 = 11+4*k by omega,show 3*r-1 = 8+3*k by omega,
      show r-1=2+k by omega,show r-2=1+k by omega,eq]
    ring
  calc
    D * ((3*r+1)*(3*r)*(3*r-1))
        = D*(3*r+1) * (3*r) * (3*r-1) := by ac_rfl
    _ = C*(3*r) * (4*r+1) * (3*r-1) := by rw [← c]; ac_rfl
    _ = B*(3*r-1) * (4*r) * (4*r+1) := by rw [← b]; ac_rfl
    _ = A * ((4*r-1)*(4*r)*(4*r+1)) := by rw [← a]; ac_rfl
    _ = B*(3*r-1)*(3*r)*(3*r+1) + A*((3*r+1)*(3*r)*(3*r-1)) + A*(r*(r-1)*(r-2)) := by
      rw [poly,← a]
      ring
    _ = (B+A)*((3*r+1)*(3*r)*(3*r-1)) + A*(r*(r-1)*(r-2)) := by ring

theorem critical_strict (hr : 3 ≤ r) : (4*r-1).choose r < star (4*r+1) r := by
  have p := Nat.choose_pos (by omega : r ≤ 4*r-2)
  have ex : 0 < (4*r-2).choose r * (r*(r-1)*(r-2)) :=
    Nat.mul_pos p (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  let d := (3*r+1)*(3*r)*(3*r-1)
  have larger : ((4*r-1).choose r + (4*r-2).choose r) * d < (4*r+1).choose r * d := by
    unfold d
    rw [critical_identity hr]
    exact Nat.lt_add_of_pos_right ex
  have h := Nat.lt_of_mul_lt_mul_right larger
  rw [Four.star,show 4*r+1-3=4*r-2 by omega]
  omega

theorem strict_tail (hr : 3 ≤ r) (hn : 4*r+1 ≤ n) : (4*r-1).choose r < star n r := by
  induction n, hn using Nat.le_induction with
  | base => exact critical_strict hr
  | succ k hk ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [star_pascal (by omega)]
      exact ih.trans_le (Nat.le_add_right _ _)

/-- It suffices to check shifted families with no cover of at most three points. -/
def Critical (r : ℕ) : Prop :=
  ∀ F : Family (4*r+1), Game F r → LargeCover F → F.card ≤ star (4*r+1) r

theorem boundary_iff (hr : 3 ≤ r) :
    Critical r ↔ Claim (4*r+1) r (star (4*r+1) r) := by
  constructor
  · intro test
    apply Four.close (by omega)
    intro F game
    by_cases large : LargeCover F
    · exact test F game large
    exact cover_bound (by omega) game.uniform large
  · intro bound F game _
    exact bound F game.uniform game.free

theorem extend_range (six : SixAt25) (seven : SevenAt29) (hr : 3 ≤ r)
    (test : ∀ t, 9 ≤ t → t ≤ r → Critical t) : Tail r := by
  induction r, hr using Nat.le_induction with
  | base => exact level3
  | succ r hr ih =>
    by_cases small : r+1 ≤ 8
    · exact through_eight six seven (by omega) small
    exact up (ih (fun t lo hi => test t lo (by omega)))
      ((boundary_iff (by omega)).mp (test (r+1) (by omega) le_rfl))

theorem reduction (six : SixAt25) (seven : SevenAt29) :
    (∀ (r : ℕ), 3 ≤ r → ∀ n : ℕ, r*4-1 ≤ n →
      f n r 4 = max ((r*4-1).choose r) (n.choose r - (n-4+1).choose r)) ↔
    (∀ r : ℕ, 9 ≤ r → Critical r) := by
  constructor
  · intro all r hr
    apply (boundary_iff (by omega)).mpr
    apply upper_iff.mp
    have h := all r (by omega) (4*r+1) (by omega)
    rw [Nat.mul_comm r 4,show 4*r+1-4+1 = 4*r+1-3 by omega] at h
    rw [h]
    exact max_le (critical_strict (by omega)).le le_rfl
  · intro checks r hr n hn
    exact basic hr (by omega) (extend_range six seven hr (fun t h _ => checks _ h) n)

end Erdos1020.FourBounds
#print axioms Erdos1020.FourBounds.critical_identity
#print axioms Erdos1020.FourBounds.critical_strict
#print axioms Erdos1020.FourBounds.reduction
