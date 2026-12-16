import Rates
import Product
import Premium
import Latest
import Bottleneck
namespace EMC.U
open Sampling
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
/-! An alternative interface for discharging CoreRows. All structural
witnesses are independent of the family being bounded. The only rule
for changing rounded coefficients must hold on every count vector. -/
namespace Assembly
open Projection Coupling

structure Ranks : Prop where
  sevenBound : Lopez29
  sixBound : RankSix
  restricted : RestrictedSix

abbrev Form := Vector → Int
def margin (r : Cert) (s : Nat → Nat) (rhs : List Nat) (m : Vector) : Int :=
  Z r.columns.flatten (fun c => stream (s c) * y m c) - H * Z rhs stream
def orderGap (k l : Nat) (m : Vector) : Int := (rate m l : Int) - rate m k

def serviceGap {α : Type} (a : Nat) (ss : List (Coupling.Slot α)) (m : Vector) : Int :=
  (total ss (fun s => s.coef * (2654208 / wt s.col) * m (key s.col)) : Int) - (a*2654208 : Nat)

def amount (ts : List Term) (m : Vector) :=
  total ts (fun p => p.z * (2654208 / wt p.c) * m (key p.c))
def liftGap (ts : List Term) (bound : Nat) (m : Vector) : Int :=
  (amount ts m : Int) - (2654208*bound : Nat)
def premiumGap (ts : List Term) (k N base : Nat) (m : Vector) : Int :=
  ((N * amount ts m + 2654208 * 1540 * m k : Nat) : Int) -
    (2654208 * ((74613+1540)*N + 1540*base) : Nat)

def Cap {α : Type} (e : Expansion 25 6 α) (T : Edge) : Prop :=
  ∀ i ∈ e.draws, ∀ a ∈ ground 25 6, (∀ x ∈ a, x.val < 9) → Earlier ((e.det i).out a) T

/-- Fixed labels used by an anchor or by a frozen deadline row. -/
inductive Anchor : Region → Edge → Prop where
  | p : Anchor .p1 P
  | q : Anchor .q1 Q
  | x : Anchor .q0low X
  | high : Anchor .q0high earlyA
  | low : Anchor .q0low earlyA

theorem Anchor.mem {v e F} (a : Anchor v e) (h : Facts v F) : Member F e := by
  cases a with
  | p => exact ⟨present_edges.1,h⟩
  | q => exact ⟨present_edges.2.1,h.2⟩
  | x => exact h.2.2.2
  | high => exact h.2.2
  | low => exact h.2.2.1

def allows {α : Type} (v : Region) (ss : List (Coupling.Slot α)) (z : α) (e : Edge) :=
  e ∈ allEdges ∧ (Anchor v e ∨ ∃ s ∈ ss, s.draw z = e)
def feasible {α : Type} (v : Region) (ss : List (Coupling.Slot α)) (z : α) :=
  ∃ a b c d, Deadline.Fits a b c d ∧ allows v ss z a ∧ allows v ss z b ∧
    allows v ss z c ∧ allows v ss z d

theorem passes {α : Type} {v F} {ss : List (Coupling.Slot α)} {z : α}
    (h : Facts v F) (ok : feasible v ss z) : Passing F ss z := by
  have yes : ∀ e, allows v ss z e → Provided F ss z e := by
    rintro e ⟨legal,a|m⟩
    · exact ⟨legal,Or.inl (a.mem h).2⟩
    · exact ⟨legal,Or.inr m⟩
  obtain ⟨a,b,c,d,fit,ha,hb,hc,hd⟩ := ok
  exact ⟨a,b,c,d,fit,yes _ ha,yes _ hb,yes _ hc,yes _ hd⟩

theorem whole {F : Family} {k : Nat} {T : Edge} (sh : Shifted F) (legal : EdgesAt k)
    (ht : T ∈ allEdges) (ear : ∀ e ∈ bucket k, Earlier T e) (absent : F T = false) :
    0 + (bucket k).length ≤ holes F k := by
  have eq : (bucket k).filter (fun e => !(F e)) = bucket k := by
    apply List.filter_eq_self.mpr
    intro e he
    cases z : F e with
    | false => rfl
    | true =>
      have := sh _ _ ht ⟨legal e he,z⟩ (ear _ he)
      simp [absent] at this
  simp [holes,eq]

/-- Every constructor either describes physical samples, describes
a proved comparison, or is an arithmetic rule for all vectors. -/
inductive Derived (v : Region) (j t : Nat) (low : Bool) : Form → Prop where
  | zero : Derived v j t low (fun _ => 0)
  | plus {f g} : Derived v j t low f → Derived v j t low g →
      Derived v j t low (fun m => f m + g m)
  | round {f g : Form} (a b : Nat) : 0 < b → Derived v j t low f →
      (∀ m, (a : Int)*f m ≤ (b : Int)*g m) → Derived v j t low g
  | move {k l} : To k l → Derived v j t low (orderGap k l)
  | row {α : Type} (draws : List α) (a : Nat) (ss : List (Coupling.Slot α)) :
      0 < draws.length → (∀ z ∈ draws, feasible v ss z) →
      (∀ s ∈ ss, Marginal draws a s) → Derived v j t low (serviceGap a ss)
  | seven {α : Type} (e : Expansion 29 7 α) {ts} : Uniform e ts →
      Derived v j t low (liftGap ts 657800)
  | six {α : Type} (e : Expansion 25 6 α) {ts} : Uniform e ts →
      Derived v j t low (liftGap ts 74613)
  | fixed {α : Type} (e : Expansion 25 6 α) {ts T} : Uniform e ts → Anchor v T → Cap e T →
      Derived v j t low (liftGap ts (74613+1540))
  | all_missing {α : Type} (e : Expansion 25 6 α) {ts T k} :
      Uniform e ts → T ∈ allEdges → Cap e T → EdgesAt k → (∀ x ∈ bucket k, Earlier T x) →
      Derived v j t low (premiumGap ts k (bucket k).length 0)
  | outside {α : Type} (e : Expansion 25 6 α) {ts T k} :
      Uniform e ts → T ∈ allEdges → Cap e T → EdgesAt k → (v = .q0high ∨ v = .q0low) →
      Derived v j t low (premiumGap ts k (extra T k) (known k))
  | varLo {k p A B} : low = true → Var.System k A B → To p k → To p j →
      (bucket j).length = 24576 → Derived v j t low (Var.lowGap p k t A B)
  | varHi {k p A B} : low = false → Var.System k A B → To k p → To j p →
      (bucket j).length = 24576 → t ≤ 100 → Derived v j t low (Var.highGap p k t A B)

variable {v : Region} {j t : Nat} {low : Bool} {F : Family}

theorem Derived.sound {f : Form} (d : Derived v j t low f) (ranks : Ranks)
    (sh : Shifted F) (nf : NoFour F) (facts : Facts v F) (p : Pivot (holes F) j t low) :
    0 ≤ f (holes F) := by
  induction d with
  | zero => exact Int.le_refl _
  | plus _ _ ih ig => exact Int.add_nonneg ih ig
  | round a b pos _ h ih =>
    have u := Int.le_trans (Int.mul_nonneg (Int.natCast_nonneg a) ih) (h (holes F))
    exact Int.le_of_mul_le_mul_left (by rw [Int.mul_zero]; exact u) (show 0 < (b : Int) by omega)
  | move h => exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr (h.rates sh))
  | row ds a ss pos good marg =>
    exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr (deadline_row sh nf ds pos a ss
      (fun z hz => passes facts (good z hz)) marg))
  | seven e u =>
    exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr (projected_row sh e _
      (fun i _ => Projection.seven ranks.sevenBound sh nf _) _ u))
  | six e u =>
    exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr (projected_row sh e _
      (fun i _ => Projection.six ranks.sixBound sh nf _) _ u))
  | fixed e u a cap =>
    exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr (projected_row sh e _
      (fun i hi => six_clique ranks.restricted sh nf _ (a.mem facts) (cap i hi)) _ u))
  | all_missing e u ht cap legal ear =>
    exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr (conditional sh nf ranks.sixBound ranks.restricted
      e _ u ht cap (Nat.zero_le _) (whole sh legal ht ear)))
  | outside e u ht cap legal both =>
    have abs : F P = false ∧ F Q = false := by
      rcases both with rfl | rfl <;> exact ⟨facts.1,facts.2.1⟩
    exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr (outside_both sh nf ranks.sixBound ranks.restricted
      e _ u ht cap _ legal abs.1 abs.2))
  | varLo b s a c n => exact Var.low_valid s a c n sh (b ▸ p)
  | varHi b s a c n ht => exact Var.high_valid s a c n ht sh (b ▸ p)

structure Realization (r : Cert) (v : Region) (j t : Nat) (low : Bool) : Prop where
  order : Derived v j t low (margin r orderS r.ord)
  deadline : Derived v j t low (margin r deadlineS r.deadline)
  fixed : Derived v j t low (margin r fixedS r.fixed)
  lift : Derived v j t low (margin r liftS r.lift)
  variance : Derived v j t low (margin r varS r.variance)

theorem Realization.core {r} (d : Realization r v j t low) (ranks : Ranks)
    (sh : Shifted F) (nf : NoFour F) (facts : Facts v F) (p : Pivot (holes F) j t low) :
    CoreRows r (holes F) :=
  ⟨Int.sub_nonneg.mp (d.order.sound ranks sh nf facts p),
   Int.sub_nonneg.mp (d.deadline.sound ranks sh nf facts p),
   Int.sub_nonneg.mp (d.fixed.sound ranks sh nf facts p),
   Int.sub_nonneg.mp (d.lift.sound ranks sh nf facts p),
   Int.sub_nonneg.mp (d.variance.sound ranks sh nf facts p)⟩

end Assembly
end EMC.U
#print axioms EMC.U.Assembly.Derived.sound
#print axioms EMC.U.Assembly.Realization.core
#check EMC.U.Assembly.Realization.core
