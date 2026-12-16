import Census
import Case50
import Case455
import Case573
import Case769
import Case789

/-! Kernel-checked end-to-end examples cover all five kinds of maps.
The remaining closed test and the two independent rank bounds are
explicit arguments in the final theorem. -/
namespace EMC.U.Projection.Concrete
open General.Critical
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192

def done : List Nat := [50,455,573,769,789]
def pending := (List.range 1012).filter (fun i => decide (i ∉ done))
def remaining := pending.all matchesMap

theorem done_ok : done.all matchesMap = true := by
  simp only [done,List.all_cons,List.all_nil,Case50.certified,Case455.certified,
    Case573.certified,Case769.certified,Case789.certified,Bool.and_true]
theorem left_count : pending.length = 1007 := by decide +kernel
theorem done_volume : Sampling.total done massAt = 3652860 := by decide +kernel

theorem complete (h : remaining = true) : Histograms := by
  apply from_evaluation
  apply List.all_eq_true.mpr
  intro i hi
  by_cases e : i ∈ done
  · exact List.all_eq_true.mp done_ok i e
  · exact List.all_eq_true.mp h i (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩)

theorem classification (six : Bound6) (seven : Bound7) (h : remaining = true) :
    ∀ n, Sets.Classified n := (complete h).all_sizes six seven

theorem via_sets (six : Lower.Six) (seven : Lower.Seven) (h : remaining = true) :
    ∀ n, Sets.Classified n := classification (Lower.six six) (Lower.seven seven) h

theorem via_cases (cases : Cases) (h : remaining = true) :
    ∀ n, Sets.Classified n := by
  obtain ⟨a,b⟩ := ranks_iff.mp (ranks_of_cases cases)
  exact classification a b h

theorem shifted_gap (six : Bound6) (seven : Bound7) (h : remaining = true) :
    Leaves.Gap33 := gap six seven (complete h).counts

theorem uncovered (six : Bound6) (seven : Bound7) (h : remaining = true)
    {n : Nat} (hn : 33 ≤ n) {F : Sets.System n}
    (hu : Sets.Uniform F) (nf : Sets.NoMatching F) (nc : ¬Sets.ThreeCover F) :
    Sets.cardinal F + min (binom (n-18) 7) (474 + (n-33)*71510) ≤ General.B n 8 :=
  deficit six seven (complete h).counts hn hu nf nc
end EMC.U.Projection.Concrete

open EMC.U.Projection.Concrete
#print EMC.General.Critical.Bound6
#print EMC.General.Critical.Bound7
#print Lower.Six
#print Lower.Seven
#print remaining
#print pending
#print done
#print matchesMap
#print evaluate
#print tally
#print representatives
#check total_inputs
#check done_volume
#check left_count
#check classification
#check via_sets
#check via_cases
#check shifted_gap
#check uncovered
#print axioms Case50.certified
#print axioms Case455.certified
#print axioms Case573.certified
#print axioms Case769.certified
#print axioms Case789.certified
#print axioms total_inputs
#print axioms done_volume
#print axioms done_ok
#print axioms left_count
#print axioms interchangeable
#print axioms tally_eq
#print axioms Histograms.counts
#print axioms classification
#print axioms via_sets
#print axioms via_cases
#print axioms shifted_gap
#print axioms uncovered
