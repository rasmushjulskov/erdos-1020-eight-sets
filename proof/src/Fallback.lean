import Weights
namespace EMC.U.Projection
open Sampling Coupling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-! A rank-six input can be sent to a different edge on the initial
nine labels. The witnesses have to satisfy the same prefix budget. This
allows arbitrary deletions on the measured lift, with no dominance
comparison between its outcome and the alternative output. -/
variable {F : Family} {L : Lift 25 6} {T : Edge}

def Nine (a : Small 25) := ∀ x ∈ a, x.val < 9
def Fallback (L : Lift 25 6) (T : Edge) : Prop :=
  ∃ A : Allocation 25, (∀ a ∈ ground 25 6, TraceOK A a (L.out a)) ∧
    ∀ a ∈ ground 25 6, Nine a → ∃ e ∈ allEdges, TraceOK A a e ∧ Earlier e T

def enlarged (G : Small 25 → Bool) : Small 25 → Bool :=
  fun a => G a || a.all (fun x => decide (x.val < 9))

theorem enlarged_clique (G : Small 25 → Bool) : Clique (enlarged G) := by
  intro a _ h
  exact (Bool.or_eq_true _ _).mpr (.inr (List.all_eq_true.mpr (fun x hx => decide_eq_true (h x hx))))

theorem mixed_free (sh : Shifted F) (nf : NoFour F) (mt : Member F T)
    (ok : Fallback L T) : FourFree 6 (enlarged (induced F L)) := by
  obtain ⟨A,usual,alt⟩ := ok
  have witness : ∀ a ∈ ground 25 6, enlarged (induced F L) a = true →
      ∃ e, Member F e ∧ TraceOK A a e := by
    intro a ha h
    rcases (Bool.or_eq_true _ _).mp h with yes | small
    · exact ⟨L.out a,⟨L.legal a ha,yes⟩,usual a ha⟩
    · have h9 : Nine a := fun x hx => of_decide_eq_true (List.all_eq_true.mp small x hx)
      obtain ⟨e,he,budget,cap⟩ := alt a ha h9
      exact ⟨e,⟨he,sh e T he mt cap⟩,budget⟩
  intro a ha b hb c hc d hd fa fb fc fd ab ac ad bc bd cd
  obtain ⟨_,ma,ta⟩ := witness a ha fa
  obtain ⟨_,mb,tb⟩ := witness b hb fb
  obtain ⟨_,mc,tc⟩ := witness c hc fc
  obtain ⟨_,md,td⟩ := witness d hd fd
  exact Deadline.no_four sh nf ma mb mc md (trace_budget ta tb tc td ab ac ad bc bd cd)

theorem fallback_loss (strong : RestrictedSix) (sh : Shifted F) (nf : NoFour F)
    (mt : Member F T) (ok : Fallback L T) : 76153 ≤ loss F 6 L.out := by
  have ub := strong _ (mixed_free sh nf mt ok) (enlarged_clique _)
  have incl : ∀ a ∈ ground 25 6, induced F L a = true → enlarged (induced F L) a = true :=
    fun _ _ h => (Bool.or_eq_true _ _).mpr (.inl h)
  have count := complementary (ground 25 6) (induced F L)
  have sz : (ground 25 6).length = 177100 := by
    rw [ground,picks_length,List.length_finRange]; decide +kernel
  have le := Nat.le_trans (compare_filters _ _ _ incl).1 ub
  unfold induced at count le
  rw [← loss_eq] at count
  omega

variable {α : Type} {E : Expansion 25 6 α} {ts : List Term}
def Alternatives (E : Expansion 25 6 α) (T : Edge) :=
  ∀ i ∈ E.draws, Fallback (E.det i) T

theorem fallback_row (strong : RestrictedSix) (sh : Shifted F) (nf : NoFour F)
    (mt : Member F T) (ok : Alternatives E T) (u : Uniform E ts) :
    2654208 * 76153 ≤ liftsum F ts :=
  projected_row sh E 76153 (fun i hi => fallback_loss strong sh nf mt (ok i hi)) ts u

theorem fallback_premium (sixBound : RankSix) (strong : RestrictedSix)
    (sh : Shifted F) (nf : NoFour F) (ht : T ∈ allEdges) (ok : Alternatives E T)
    (u : Uniform E ts) {k N base : Nat} (knownBound : base ≤ holes F k)
    (ifAbsent : F T = false → base + N ≤ holes F k) :
    2654208 * (76153 * N + 1540 * base) ≤
      N * liftsum F ts + 2654208 * 1540 * holes F k := by
  cases h : F T with
  | false =>
    have u0 := projected_row sh E 74613 (fun i _ => six sixBound sh nf _) ts u
    have hu := Nat.mul_le_mul_left N u0
    have lo := ifAbsent h
    omega
  | true =>
    have hu := Nat.mul_le_mul_left N (fallback_row strong sh nf ⟨ht,h⟩ ok u)
    omega
end EMC.U.Projection
#print axioms EMC.U.Projection.mixed_free
#print axioms EMC.U.Projection.fallback_loss
#print axioms EMC.U.Projection.fallback_premium
