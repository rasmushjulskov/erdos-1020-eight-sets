import Endpoint
import ReuseEvidence

/-! The shortest remaining interface. Equal reference histograms and
compatible caps permit repeated use of the same proved projection.
Five original maps are certified. Two of them occupy the same class. -/
namespace EMC.U.Projection.Concrete.Reuse
open Pricing General.Critical
set_option maxHeartbeats 26000000
set_option maxRecDepth 150000
set_option Elab.async false

def outstanding := keep.filter (fun i => decide (i ∉ done))
def checkRest := outstanding.all matchesMap
theorem remaining_count : outstanding.length = 968 := by decide +kernel

theorem passed (h : checkRest = true) : Passed := by
  intro i hi
  by_cases e : i ∈ done
  · exact List.all_eq_true.mp done_ok i e
  · exact List.all_eq_true.mp h i (List.mem_filter.mpr ⟨hi,decide_eq_true e⟩)

theorem maps (h : checkRest = true) : Frontier.Maps := by
  have p := passed h
  exact ⟨
    reused P1High.checked (correct P1High.boxes_checked) p VerifyP1High.columns VerifyP1High.rows
      VerifyP1High.totals VerifyP1High.agree,
    reused P1Low.checked (correct P1Low.boxes_checked) p VerifyP1Low.columns VerifyP1Low.rows
      VerifyP1Low.totals VerifyP1Low.agree,
    reused Q1High.checked (correct Q1High.boxes_checked) p VerifyQ1High.columns VerifyQ1High.rows
      VerifyQ1High.totals VerifyQ1High.agree,
    reused Q1Low.checked (correct Q1Low.boxes_checked) p VerifyQ1Low.columns VerifyQ1Low.rows
      VerifyQ1Low.totals VerifyQ1Low.agree,
    reused Q0High.checked (correct Q0High.boxes_checked) p VerifyQ0High.columns VerifyQ0High.rows
      VerifyQ0High.totals VerifyQ0High.agree,
    reused Q0Low.checked (correct Q0Low.boxes_checked) p VerifyQ0Low.columns VerifyQ0Low.rows
      VerifyQ0Low.totals VerifyQ0Low.agree⟩

theorem all_sizes (six : Bound6) (seven : Bound7) (h : checkRest = true) :
    ∀ n, Sets.Classified n := Frontier.all_sizes six seven (maps h)

theorem using_sets (six : Lower.Six) (seven : Lower.Seven) (h : checkRest = true) :
    ∀ n, Sets.Classified n := all_sizes (Lower.six six) (Lower.seven seven) h

theorem gap33 (six : Bound6) (seven : Bound7) (h : checkRest = true) :
    Leaves.Gap33 := Frontier.gap six seven (maps h)

theorem uncovered (six : Bound6) (seven : Bound7) (h : checkRest = true)
    {n : Nat} (hn : 33 ≤ n) {F : Sets.System n}
    (hu : Sets.Uniform F) (nf : Sets.NoMatching F) (nc : ¬Sets.ThreeCover F) :
    Sets.cardinal F + min (binom (n-18) 7) (474 + (n-33)*71510) ≤ General.B n 8 :=
  Frontier.deficit six seven (maps h) hn hu nf nc
end EMC.U.Projection.Concrete.Reuse
open EMC.U.Projection.Concrete.Reuse
#print checkRest
#print outstanding
#print keep
#check kept
#check remaining_count
#check all_sizes
#check using_sets
#check gap33
#check uncovered
#print axioms selected
#print axioms kept
#print axioms remaining_count
#print axioms maps
#print axioms all_sizes
#print axioms using_sets
#print axioms gap33
#print axioms uncovered
