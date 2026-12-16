import P1HighFour
import P1LowFour
import Q1HighFour
import Q1LowFour
import Q0HighFour
import Q0LowFour
import Weights
import Realized
import P1HighCuts
import P1LowCuts
import Q1HighCuts
import Q1LowCuts
import Q0HighCuts
import Q0LowCuts
namespace EMC.U.Assembly
open Projection
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
/-! Final target retaining explicit, family-independent sampling and
incidence obligations. No lower-rank claim is defined as an axiom. -/
def weighted (a : Nat) (f : Form) : Form := fun m => (a : Int)*f m

inductive LiftRow (v : Region) : Form → Prop where
  | seven {α : Type} (e : Expansion 29 7 α) {ts} (a : Nat) : Uniform e ts →
      LiftRow v (weighted a (liftGap ts 657800))
  | six {α : Type} (e : Expansion 25 6 α) {ts} (a : Nat) : Uniform e ts →
      LiftRow v (weighted a (liftGap ts 74613))
  | fixed {α : Type} (e : Expansion 25 6 α) {ts T} (a : Nat) : Uniform e ts → Anchor v T → Cap e T →
      LiftRow v (weighted a (liftGap ts 76153))
  | profile {α : Type} (e : Expansion 25 6 α) {ts T k} (a : Nat) :
      Uniform e ts → T ∈ allEdges → Cap e T → Normal k → (∀ x ∈ bucket k, Earlier T x) →
      LiftRow v (premium ts k a (bucket k).length 0)
  | partialProfile {α : Type} (e : Expansion 25 6 α) {ts T k} (a : Nat) :
      Uniform e ts → T ∈ allEdges → Cap e T → Normal k → 0 < extra T k →
      (v = .q0high ∨ v = .q0low) → LiftRow v (premium ts k a (extra T k) (known k))

theorem scaled {v j t b f} (d : Derived v j t b f) (a : Nat) : Derived v j t b (weighted a f) :=
  .round a 1 (by decide) d (fun m => by simp [weighted])

theorem LiftRow.derived {v j t b f} (d : LiftRow v f) : Derived v j t b f := by
  cases d with
  | seven e a h => exact scaled (.seven e h) a
  | six e a h => exact scaled (.six e h) a
  | fixed e a h w c => exact scaled (.fixed e h w c) a
  | profile e a h ht c n ear =>
    exact weighted_premium n n.2.1 (.all_missing e h ht c n.1 ear) a
  | partialProfile e a h ht c n pos reg =>
    exact weighted_premium n pos (.outside e h ht c n.1 reg) a

def Projected (v : Region) (r : Cert) : Prop :=
  ∃ xs : List Form, (∀ f ∈ xs, LiftRow v f) ∧
    ∀ m : Vector, margin r liftS r.lift m = Z xs (fun x => x m)

def subtotal (rs : List Four.Record) (m : Vector) : Int :=
  (Sampling.total rs (fun x => x.c*rate m x.k) : Int) - Sampling.total rs (fun x => x.a*common)

def residualDeadline (r : Cert) (rs : List Four.Record) : Form :=
  fun m => margin r deadlineS r.deadline m - subtotal rs m

structure Target (r : Cert) (v : Region) (j t : Nat) (b : Bool) (cs : List Cuts.Cut) (rs : List Four.Record) : Prop where
  order : Routes r
  deadline : Services v (residualDeadline r rs)
  lift : Projected v r
  slices : Cuts.physical j t b cs
  variance : Cuts.transpose r t b cs

theorem Target.need {r v j t b cs rs} (d : Target r v j t b cs rs)
    (ok : ∀ c ∈ cs, Cuts.Good j b c) (singles : rs.all Four.check = true)
    (fr : Derived v j t b (margin r fixedS r.fixed)) (ranks : Ranks) : Need r v j t b := by
  intro F sh nf _ facts p
  have row {s rhs} (proof : Derived v j t b (margin r s rhs)) : Row r (holes F) s rhs :=
    Int.sub_nonneg.mp (proof.sound ranks sh nf facts p)
  obtain ⟨xs,rows,eq⟩ := d.lift
  refine ⟨row (order_rows d.order),?_,row fr,
    row (reindex xs id (fun x hx => (rows x hx).derived) eq),
    row (Cuts.variance ok d.slices d.variance)⟩
  have rest : Derived v j t b (residualDeadline r rs) := service_rows d.deadline
  have nonneg : 0 ≤ subtotal rs (holes F) :=
    Int.sub_nonneg.mpr (Int.ofNat_le.mpr (Four.sum singles sh nf))
  have larger : subtotal rs (holes F) ≤ margin r deadlineS r.deadline (holes F) :=
    Int.sub_nonneg.mp (rest.sound ranks sh nf facts p)
  exact Int.sub_nonneg.mp (Int.le_trans nonneg larger)

structure Work : Prop where
  p1high : Target P1High.cert .p1 2397256 46 false Cuts.P1High.cuts Four.P1High.rows
  p1low : Target P1Low.cert .p1 2397256 46 true Cuts.P1Low.cuts Four.P1Low.rows
  q1high : Target Q1High.cert .q1 2658888 49 false Cuts.Q1High.cuts Four.Q1High.rows
  q1low : Target Q1Low.cert .q1 2658888 49 true Cuts.Q1Low.cuts Four.Q1Low.rows
  q0high : Target Q0High.cert .q0high 2658888 67 false Cuts.Q0High.cuts Four.Q0High.rows
  q0low : Target Q0Low.cert .q0low 2658888 67 true Cuts.Q0Low.cuts Four.Q0Low.rows
  frozenP1High : Services .p1 (margin P1High.cert fixedS P1High.cert.fixed)
  frozenP1Low : Services .p1 (margin P1Low.cert fixedS P1Low.cert.fixed)
  frozenQ1High : Services .q1 (margin Q1High.cert fixedS Q1High.cert.fixed)
  frozenQ1Low : Services .q1 (margin Q1Low.cert fixedS Q1Low.cert.fixed)
  frozenQ0Low : Services .q0low (margin Q0Low.cert fixedS Q0Low.cert.fixed)

theorem Work.inputs (d : Work) (ranks : Ranks) : Inputs :=
  ⟨d.p1high.need Cuts.P1High.valid Four.P1High.valid (service_rows d.frozenP1High) ranks,
   d.p1low.need Cuts.P1Low.valid Four.P1Low.valid (service_rows d.frozenP1Low) ranks,
   d.q1high.need Cuts.Q1High.valid Four.Q1High.valid (service_rows d.frozenQ1High) ranks,
   d.q1low.need Cuts.Q1Low.valid Four.Q1Low.valid (service_rows d.frozenQ1Low) ranks,
   d.q0high.need Cuts.Q0High.valid Four.Q0High.valid Q0High.no_fixed_rows ranks,
   d.q0low.need Cuts.Q0Low.valid Four.Q0Low.valid (service_rows d.frozenQ0Low) ranks⟩

theorem shifted33 (a : Ranks) (d : Work) {F : Family} (sh : Shifted F) (nf : NoFour F)
    (ext : 0 < misses F (first 3)) : card F ≤ 8030757 :=
  shifted_exterior (d.inputs a) sh nf ext

theorem bound33 (a : Ranks) (d : Work) (F : Family) (nf : NoFour F) :
    card F ≤ 8031231 ∧ (card F = 8031231 ↔ FullStar F) :=
  unrestricted33 (d.inputs a) F nf
end EMC.U.Assembly

#print EMC.U.Assembly.Ranks
#print EMC.U.Assembly.Work
#print EMC.U.Assembly.Target
#print EMC.U.Assembly.Routes
#print EMC.U.Assembly.Services
#print EMC.U.Assembly.Projected
#print EMC.U.Cuts.physical
#print EMC.U.Cuts.transpose
#check EMC.U.Assembly.Work.inputs
#print axioms EMC.U.Assembly.Work.inputs
#check EMC.U.Assembly.shifted33
#print axioms EMC.U.Assembly.shifted33
#check EMC.U.Assembly.bound33
#print axioms EMC.U.Assembly.bound33
