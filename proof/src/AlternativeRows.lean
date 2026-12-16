import Fallback
import Targets

/-! Permit the deterministic cap argument or a separate feasible
fallback for the first-nine clique on every premium row. -/
namespace EMC.U.Assembly
open Projection Sampling
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
inductive Flexible (v : Region) : Form → Prop where
  | usual {f} : LiftRow v f → Flexible v f
  | fixed {α : Type} (e : Expansion 25 6 α) {ts T} (a : Nat) :
      Uniform e ts → Anchor v T → Alternatives e T →
      Flexible v (weighted a (liftGap ts 76153))
  | profile {α : Type} (e : Expansion 25 6 α) {ts T k} (a : Nat) :
      Uniform e ts → T ∈ allEdges → Alternatives e T → Normal k → (∀ x ∈ bucket k, Earlier T x) →
      Flexible v (premium ts k a (bucket k).length 0)
  | partialProfile {α : Type} (e : Expansion 25 6 α) {ts T k} (a : Nat) :
      Uniform e ts → T ∈ allEdges → Alternatives e T → Normal k → 0 < extra T k →
      (v = .q0high ∨ v = .q0low) → Flexible v (premium ts k a (extra T k) (known k))

variable {v : Region} {j t : Nat} {b : Bool} {F : Family}
theorem round_safe {k N base a ts m} (ok : Normal k) (pos : 0 < N)
    (h : 0 ≤ premiumGap ts k N base m) : 0 ≤ premium ts k a N base m := by
  have u := Int.le_trans (Int.mul_nonneg (Int.natCast_nonneg a) h)
    (premium_round ok pos ts a base m)
  exact Int.le_of_mul_le_mul_left (by rw [Int.mul_zero]; exact u) (show 0 < (N : Int) by omega)

theorem Flexible.sound {f : Form} (d : Flexible v f) (ranks : Ranks)
    (sh : Shifted F) (nf : NoFour F) (facts : Facts v F) (p : Pivot (holes F) j t b) :
    0 ≤ f (holes F) := by
  cases d with
  | usual h => exact h.derived.sound ranks sh nf facts p
  | fixed e a u w cap =>
    exact Int.mul_nonneg (Int.natCast_nonneg a) (Int.sub_nonneg.mpr (Int.ofNat_le.mpr
      (fallback_row ranks.restricted sh nf (w.mem facts) cap u)))
  | profile e a u ht cap ok ear =>
    apply round_safe ok ok.2.1
    exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr (fallback_premium ranks.sixBound ranks.restricted
      sh nf ht cap u (Nat.zero_le _) (whole sh ok.1 ht ear)))
  | @partialProfile α e ts T k a u ht cap ok pos both =>
    have abs : F P = false ∧ F Q = false := by
      rcases both with rfl | rfl <;> exact ⟨facts.1,facts.2.1⟩
    have knownBound : known k ≤ holes F k := by
      rw [known,either_eq,holes]
      apply (compare_filters _ _ _ ?_).1
      intro x hx z
      rcases (Bool.or_eq_true _ _).mp z with l|r
      · simp [forced_missing sh present_edges.1 abs.1 (ok.1 x hx) l]
      · simp [forced_missing sh present_edges.2.1 abs.2 (ok.1 x hx) r]
    apply round_safe ok pos
    exact Int.sub_nonneg.mpr (Int.ofNat_le.mpr (fallback_premium ranks.sixBound ranks.restricted
      sh nf ht cap u knownBound (excluded sh ok.1 abs.1 abs.2 ht)))

def Lifts (v : Region) (r : Cert) : Prop :=
  ∃ xs : List Form, (∀ f ∈ xs, Flexible v f) ∧
    ∀ m : Vector, margin r liftS r.lift m = Z xs (fun x => x m)

theorem Projected.flexible {r} (h : Projected v r) : Lifts v r := by
  obtain ⟨xs,rows,eq⟩ := h
  exact ⟨xs,fun f hf => .usual (rows f hf),eq⟩

theorem Lifts.sound {r} (h : Lifts v r) (ranks : Ranks)
    (sh : Shifted F) (nf : NoFour F) (facts : Facts v F) (p : Pivot (holes F) j t b) :
    0 ≤ margin r liftS r.lift (holes F) := by
  obtain ⟨xs,rows,eq⟩ := h
  rw [eq]
  clear eq
  induction xs with
  | nil => exact Int.le_refl _
  | cons f xs ih =>
    exact Int.add_nonneg ((rows f (by simp)).sound ranks sh nf facts p)
      (ih (fun g hg => rows g (List.mem_cons_of_mem _ hg)))

structure PhysicalRows (r : Cert) (v : Region) (rs : List Four.Record) : Prop where
  deadline : Services v (residualDeadline r rs)
  lift : Lifts v r

theorem PhysicalRows.need {r cs rs} (d : PhysicalRows r v rs) (ord : Routes r)
    (slices : Cuts.physical j t b cs) (trans : Cuts.transpose r t b cs)
    (ok : ∀ c ∈ cs, Cuts.Good j b c) (singles : rs.all Four.check = true)
    (fr : Derived v j t b (margin r fixedS r.fixed)) (ranks : Ranks) : Need r v j t b := by
  intro F sh nf _ facts p
  have row {s rhs} (proof : Derived v j t b (margin r s rhs)) : Row r (holes F) s rhs :=
    Int.sub_nonneg.mp (proof.sound ranks sh nf facts p)
  refine ⟨row (order_rows ord),?_,row fr,Int.sub_nonneg.mp (d.lift.sound ranks sh nf facts p),
    row (Cuts.variance ok slices trans)⟩
  have rest : Derived v j t b (residualDeadline r rs) := service_rows d.deadline
  have nonneg : 0 ≤ subtotal rs (holes F) :=
    Int.sub_nonneg.mpr (Int.ofNat_le.mpr (Four.sum singles sh nf))
  have larger : subtotal rs (holes F) ≤ margin r deadlineS r.deadline (holes F) :=
    Int.sub_nonneg.mp (rest.sound ranks sh nf facts p)
  exact Int.sub_nonneg.mp (Int.le_trans nonneg larger)
end EMC.U.Assembly
#print axioms EMC.U.Assembly.PhysicalRows.need
