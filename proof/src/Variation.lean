import Rounding
namespace EMC.U.Cuts
open Assembly
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
/-! Variance inputs in physical and arithmetic pieces. The first is a
family-independent construction of the slices. The second just matches
the signed integer sums on an arbitrary vector, including rounding. -/

def GridData (j t : Nat) (b : Bool) (c : Cut) : Prop :=
  ∃ A B : Vector → Nat, Nonempty (Var.System c.k A B) ∧ Agrees c A B ∧
    (bucket j).length = 24576 ∧
    if b then To c.p c.k ∧ To c.p j else To c.k c.p ∧ To j c.p ∧ t ≤ 100

def form (t : Nat) (b : Bool) (c : Cut) : Form := if b then low c t else high c t
def physical (j t : Nat) (b : Bool) (cs : List Cut) : Prop :=
  ∀ c ∈ cs, Good j b c → GridData j t b c
def transpose (r : Cert) (t : Nat) (b : Bool) (cs : List Cut) : Prop :=
  ∀ m : Vector, margin r varS r.variance m = Z cs (fun c => form t b c m)

theorem one_row {v j t b c} (grid : GridData j t b c) :
    Derived v j t b (form t b c) := by
  obtain ⟨A,B,⟨s⟩,h,n,cmp⟩ := grid
  cases b with
  | false =>
    exact Derived.round c.a (common*1600) (by decide +kernel)
      (.varHi rfl s cmp.1 cmp.2.1 n cmp.2.2) (roundedHi h t)
  | true =>
    exact Derived.round c.a (common*1600) (by decide +kernel)
      (.varLo rfl s cmp.1 cmp.2 n) (roundedLo h t)

theorem collect {α : Type} {v j t b} (xs : List α) (f : α → Form)
    (all : ∀ x ∈ xs, Derived v j t b (f x)) :
    Derived v j t b (fun m => Z xs (fun x => f x m)) := by
  induction xs with
  | nil => exact .zero
  | cons x xs ih =>
    exact .plus (all x (by simp)) (ih fun y hy => all y (by simp [hy]))

theorem variance {v j t b r cs} (ok : ∀ c ∈ cs, Good j b c)
    (grid : physical j t b cs) (eq : transpose r t b cs) :
    Derived v j t b (margin r varS r.variance) := by
  rw [show margin r varS r.variance = fun m => Z cs (fun c => form t b c m) from funext eq]
  exact collect cs (form t b) (fun c hc => one_row (grid c hc (ok c hc)))

end EMC.U.Cuts
#print axioms EMC.U.Cuts.variance
#check EMC.U.Cuts.variance
