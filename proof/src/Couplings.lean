import Profiles
namespace EMC.U.Coupling
open Sampling Deadline
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {α : Type}

def missed (F : Family) (e : Edge) : Nat := if F e then 0 else 1
def multiplicity (draws : List α) (f : α → Edge) (e : Edge) :=
  (draws.filter fun z => decide (f z = e)).length

theorem fiber (F : Family) (draws : List α) (f : α → Edge)
    (support : List Edge) (sub : ∀ z ∈ draws, f z ∈ support) :
    total draws (fun z => missed F (f z)) ≤
      total (support.filter fun e => !(F e)) (multiplicity draws f) := by
  let ys := support.filter fun e => !(F e)
  have change' : total ys (multiplicity draws f) =
      total draws (fun z => (ys.filter fun e => decide (f z = e)).length) := by
    unfold multiplicity
    simp only [← Sampling.count]
    exact interchange ys draws (fun e z => if decide (f z = e) then 1 else 0)
  rw [change']
  apply mono
  intro z hz
  cases h : F (f z) with
  | true => simp [missed,h]
  | false =>
    have mem : f z ∈ ys := List.mem_filter.mpr ⟨sub z hz,by simp [h]⟩
    have one : f z ∈ ys.filter (fun e => decide (f z = e)) :=
      List.mem_filter.mpr ⟨mem,by simp⟩
    rw [show missed F (f z) = 1 by simp [missed,h]]
    exact List.length_pos_of_mem one

structure Slot (α : Type) where
  col : Nat
  coef : Nat
  draw : α → Edge

def charge (F : Family) (s : Slot α) : Nat :=
  s.coef * (2654208 / wt s.col) * holes F (key s.col)

/-- This condition concerns individual physical sets, independently of
the family. The inequality includes any marginal inflation and rounding. -/
def Marginal (draws : List α) (weight : Nat) (s : Slot α) : Prop :=
  (∀ z ∈ draws, s.draw z ∈ bucket (key s.col)) ∧
  ∀ e ∈ bucket (key s.col),
    weight * 2654208 * multiplicity draws s.draw e ≤
      draws.length * (s.coef * (2654208 / wt s.col))

theorem slot_bound (F : Family) {draws : List α} {weight : Nat} {s : Slot α}
    (m : Marginal draws weight s) :
    weight * 2654208 * total draws (fun z => missed F (s.draw z)) ≤
      draws.length * charge F s := by
  have a := Nat.mul_le_mul_left (weight*2654208) (fiber F draws s.draw _ m.1)
  apply Nat.le_trans a
  rw [← Sampling.mul,charge,← Nat.mul_assoc draws.length, Nat.mul_comm _ (holes _ _),holes,← const]
  exact mono _ (fun x hx => m.2 x (List.mem_filter.mp hx).1)

def Provided (F : Family) (slots : List (Slot α)) (z : α) (e : Edge) : Prop :=
  e ∈ allEdges ∧ (F e = true ∨ ∃ s ∈ slots, s.draw z = e)

def Passing (F : Family) (slots : List (Slot α)) (z : α) : Prop :=
  ∃ a b c d, Fits a b c d ∧ Provided F slots z a ∧ Provided F slots z b ∧
    Provided F slots z c ∧ Provided F slots z d

theorem forced {F : Family} (sh : Shifted F) (nf : NoFour F)
    {slots : List (Slot α)} {z : α} (p : Passing F slots z) :
    1 ≤ total slots (fun s => missed F (s.draw z)) := by
  apply Classical.byContradiction
  intro no
  have allgood : ∀ s ∈ slots, F (s.draw z) = true := by
    intro s hs
    have aux (l : List (Slot α)) (m : s ∈ l) :
        missed F (s.draw z) ≤ total l (fun t => missed F (t.draw z)) := by
      induction l with
      | nil => simp at m
      | cons t l ih =>
        rw [total]
        rcases List.mem_cons.mp m with rfl | rest
        · omega
        · have := ih rest; omega
    have le := aux slots hs
    cases e : F (s.draw z) with
    | true => rfl
    | false =>
      rw [show missed F (s.draw z) = 1 by simp [missed,e]] at le
      exact False.elim (no le)
  have mem : ∀ e, Provided F slots z e → Member F e := by
    rintro e ⟨he,h | ⟨s,hs,rfl⟩⟩
    · exact ⟨he,h⟩
    · exact ⟨he,allgood s hs⟩
  obtain ⟨a,b,c,d,fit,pa,pb,pc,pd⟩ := p
  exact no_four sh nf (mem a pa) (mem b pb) (mem c pc) (mem d pd) fit

/-- Handles repetitions of a slot, known members, arbitrary finite joint
distributions with repetitions, and nonuniform marginals. -/
theorem deadline_row {F : Family} (sh : Shifted F) (nf : NoFour F)
    (draws : List α) (pos : 0 < draws.length) (weight : Nat) (slots : List (Slot α))
    (fit : ∀ z ∈ draws, Passing F slots z)
    (marg : ∀ s ∈ slots, Marginal draws weight s) :
    weight * 2654208 ≤ total slots (charge F) := by
  have low := mono draws (f := fun _ => 1)
    (g := fun z => total slots (fun s => missed F (s.draw z)))
    (fun z hz => forced sh nf (fit z hz))
  rw [const,Nat.mul_one,interchange draws slots (fun z s => missed F (s.draw z))] at low
  have high := mono slots
    (f:=fun s => weight*2654208*total draws (fun z => missed F (s.draw z)))
    (g:=fun s => draws.length * charge F s) (fun s hs => slot_bound F (marg s hs))
  rw [Sampling.mul,Sampling.mul] at high
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_comm draws.length (weight*2654208)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ low) high

end EMC.U.Coupling
#print axioms EMC.U.Coupling.deadline_row
#check EMC.U.Coupling.deadline_row
