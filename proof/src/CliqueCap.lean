import Credit

/-! A sufficient certificate for every six-set in the initial nine points.
At most three of those labels can be absent, regardless of the shuffling
used on the other sites.  We only count free labels and fourth sites. -/
namespace EMC.U.Projection
open Sampling Deadline
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def nineLabels : Small 25 := (List.finRange 25).filter (fun i => decide (i.val < 9))
def initialSites (A : Allocation 25) :=
  A.free.filter (fun z => decide (z.1.val < 9))
def fourths (A : Allocation 25) (t : Nat) :=
  total A.groups fun g => if g.last.val < t then 1 else 0
def capCheck (A : Allocation 25) (T : Edge) : Bool :=
  ((initialSites A).map Prod.fst).isPerm nineLabels &&
  points.all fun i => decide (cnt (i.val+1) T ≤
    (capacity (i.val+1) (initialSites A) - 3) + fourths A (i.val+1))

variable {a : Small 25} {T : Edge} {A : Allocation 25}

theorem three_only (ha : a ∈ ground 25 6) (h9 : Nine a) :
    (nineLabels.filter (fun i => decide (i ∉ a))).length ≤ 3 := by
  obtain ⟨sub,sz⟩ := (mem_picks _ _ _).mp ha
  have nd := (show (List.finRange 25).Nodup by decide +kernel).sublist sub
  have lower := nd.length_le_of_subset
    (show a ⊆ nineLabels.filter (fun i => decide (i ∈ a)) by
      intro i hi
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨sub.subset hi,decide_eq_true (h9 i hi)⟩,
        decide_eq_true hi⟩)
  have both := complementary nineLabels (fun i => decide (i ∈ a))
  have len : nineLabels.length = 9 := by decide +kernel
  simp only [decide_not] at *
  omega

theorem initial_pay (ha : a ∈ ground 25 6) (h9 : Nine a)
    (perm : ((initialSites A).map Prod.fst).Perm nineLabels) (t : Nat) :
    capacity t (initialSites A) - 3 ≤ pay a t A.free := by
  let miss := fun i : Fin 25 => if decide (i ∉ a) then 1 else 0
  have lost : total (initialSites A) (fun z => miss z.1) ≤ 3 := by
    rw [← Witness.total_map,Cuts.Coordinate.total_perm perm,Sampling.count]
    exact three_only ha h9
  have localBound : capacity t (initialSites A) ≤ pay a t (initialSites A) +
      total (initialSites A) (fun z => miss z.1) := by
    unfold capacity pay
    rw [← Sampling.add]
    apply Sampling.mono
    intro z _
    by_cases hz : z.1 ∈ a
    · simp [one,hz]
    · simp [one,miss,hz,site]; split <;> decide
  have larger : pay a t (initialSites A) ≤ pay a t A.free := by
    rw [pay,initialSites,Sampling.restricted,pay]
    apply Sampling.mono
    intro z _
    split <;> omega
  omega

theorem cap_sound (h : capCheck A T = true) (ha : a ∈ ground 25 6) (h9 : Nine a) :
    TraceOK A a T := by
  obtain ⟨perm,prefixes⟩ := (Bool.and_eq_true _ _).mp h
  apply fitsAll_iff.mp
  apply List.all_eq_true.mpr
  intro i hi
  have base := of_decide_eq_true (List.all_eq_true.mp prefixes i hi)
  apply decide_eq_true
  apply Nat.le_trans base
  apply Nat.add_le_add (initial_pay ha h9 (List.isPerm_iff.mp perm) _)
  apply Sampling.mono
  intro g _
  simp only [grant]
  split <;> omega

theorem cap_fallback {C : Cert} {R : Scatter.Recipe C 25 6} (ht : T ∈ allEdges)
    (ok : ∀ a, capCheck (R.budget a) T = true) : Scatter.FallbackSite R T :=
  fun s _ ha h9 => ⟨T,ht,cap_sound (ok s) ha h9,Trace.earlier_refl _⟩

end EMC.U.Projection
#print axioms EMC.U.Projection.cap_fallback
