import Projection
import Literals
namespace EMC.U.Projection
open Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {F : Family}

/-- If the bottleneck is absent, count the additional excluded region
by inclusion-exclusion outside the two already excluded regions. -/
def extra (T : Edge) (k : Nat) :=
  num (later T) k - either (both (later P) (later T)) (both (later Q) (later T)) k

def known (k : Nat) := either (later P) (later Q) k

theorem excluded {T : Edge} {k : Nat} (sh : Shifted F)
    (legal : ∀ e ∈ bucket k, e ∈ allEdges)
    (hp : F P = false) (hq : F Q = false) (ht : T ∈ allEdges) (neg : F T = false) :
    known k + extra T k ≤ holes F k := by
  let prev := fun e => testOn (later P) e || testOn (later Q) e
  let new := testOn (later T)
  have incl : ∀ e ∈ bucket k, (prev e || new e) = true → (!(F e)) = true := by
    intro e he z
    simp only [prev,new,Bool.or_eq_true] at z
    rcases z with (a|b)|c
    · simp [forced_missing sh present_edges.1 hp (legal e he) a]
    · simp [forced_missing sh present_edges.2.1 hq (legal e he) b]
    · simp [forced_missing sh ht neg (legal e he) c]
  have dom := (compare_filters (bucket k) _ _ incl).1
  have le := (compare_filters (bucket k) (fun e => prev e && new e) new
    (fun _ _ h => ((Bool.and_eq_true _ _).mp h).2)).1
  rw [← union_count] at dom
  have eq : either (both (later P) (later T)) (both (later Q) (later T)) k =
      ((bucket k).filter (fun e => prev e && new e)).length := by
    rw [either_eq]
    apply congrArg List.length
    apply List.filter_congr
    intro e _
    simp only [test_both,prev,new]
    cases testOn (later P) e <;> cases testOn (later Q) e <;> cases testOn (later T) e <;> rfl
  have knownEq : known k = ((bucket k).filter prev).length := either_eq _ _ _
  rw [knownEq,extra,eq,num_eq]
  change ((bucket k).filter prev).length + (((bucket k).filter new).length -
    ((bucket k).filter (fun e => prev e && new e)).length) ≤ _
  unfold holes
  omega

/-- Two alternatives yield a single linear inequality at the physical
profile counts. N need not be the whole size of the witness profile. -/
theorem conditional {α : Type} (sh : Shifted F) (nf : NoFour F)
    (sixBound : RankSix) (strong : RestrictedSix)
    (L : Expansion 25 6 α) (terms : List Term) (uni : Uniform L terms)
    {T : Edge} (ht : T ∈ allEdges)
    (cap : ∀ i ∈ L.draws, ∀ a ∈ ground 25 6, (∀ x ∈ a, x.val < 9) →
      Earlier ((L.det i).out a) T)
    {k N base : Nat} (knownBound : base ≤ holes F k)
    (ifAbsent : F T = false → base + N ≤ holes F k) :
    2654208 * ((74613 + 1540) * N + 1540 * base) ≤
      N * liftsum F terms + 2654208 * 1540 * holes F k := by
  cases h : F T with
  | false =>
    have u := projected_row sh L 74613 (fun i _ => six sixBound sh nf _) terms uni
    have hu := Nat.mul_le_mul_left N u
    have lo := ifAbsent h
    omega
  | true =>
    have u := projected_row sh L (74613+1540)
      (fun i hi => six_clique strong sh nf _ ⟨ht,h⟩ (cap i hi)) terms uni
    have hu := Nat.mul_le_mul_left N u
    omega

theorem outside_both {α : Type} (sh : Shifted F) (nf : NoFour F)
    (sixBound : RankSix) (strong : RestrictedSix)
    (L : Expansion 25 6 α) (terms : List Term) (uni : Uniform L terms)
    {T : Edge} (ht : T ∈ allEdges)
    (cap : ∀ i ∈ L.draws, ∀ a ∈ ground 25 6, (∀ x ∈ a, x.val < 9) →
      Earlier ((L.det i).out a) T)
    (k : Nat) (legal : ∀ e ∈ bucket k, e ∈ allEdges)
    (hp : F P = false) (hq : F Q = false) :
    2654208 * ((74613 + 1540) * extra T k + 1540 * known k) ≤
      extra T k * liftsum F terms + 2654208 * 1540 * holes F k := by
  have knownBound : known k ≤ holes F k := by
    rw [known,either_eq,holes]
    apply (compare_filters _ _ _ ?_).1
    intro e he z
    rcases (Bool.or_eq_true _ _).mp z with a|b
    · simp [forced_missing sh present_edges.1 hp (legal e he) a]
    · simp [forced_missing sh present_edges.2.1 hq (legal e he) b]
  exact conditional sh nf sixBound strong L terms uni ht cap knownBound
    (excluded sh legal hp hq ht)

end EMC.U.Projection
#print axioms EMC.U.Projection.outside_both
#check EMC.U.Projection.outside_both
