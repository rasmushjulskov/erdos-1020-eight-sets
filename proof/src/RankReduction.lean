import AllMapsChecked

/-! No histogram, projection, map, or numerical evaluation assumption
remains. The statements for sizes 6 and 7 are still explicit inputs. -/
namespace EMC.U.Projection.Concrete.Blocks
open General.Critical

theorem maps : Frontier.Maps := Reuse.maps complete_check

theorem all_sizes (six : Bound6) (seven : Bound7) : ∀ n, Sets.Classified n :=
  Reuse.all_sizes six seven complete_check

theorem from_lists (six : Lower.Six) (seven : Lower.Seven) : ∀ n, Sets.Classified n :=
  Reuse.using_sets six seven complete_check

theorem gap33 (six : Bound6) (seven : Bound7) : Leaves.Gap33 :=
  Reuse.gap33 six seven complete_check

theorem at33 (six : Bound6) (seven : Bound7) : Sets.Largest 33 8031231 :=
  (show General.value 33 = 8031231 by decide +kernel) ▸ (all_sizes six seven 33).1

theorem uncovered (six : Bound6) (seven : Bound7)
    {n : Nat} (hn : 33 ≤ n) {F : Sets.System n}
    (hu : Sets.Uniform F) (nf : Sets.NoMatching F) (nc : ¬Sets.ThreeCover F) :
    Sets.cardinal F + min (binom (n-18) 7) (474 + (n-33)*71510) ≤ General.B n 8 :=
  Reuse.uncovered six seven complete_check hn hu nf nc
end EMC.U.Projection.Concrete.Blocks
open EMC.U.Projection.Concrete.Blocks
#print EMC.General.Critical.Bound6
#print EMC.General.Critical.Bound7
#print EMC.Leaves.Gap33
#print EMC.Sets.Classified
#print EMC.Sets.Extremizers
#print EMC.General.value
#check complete_check
#check maps
#check all_sizes
#check from_lists
#check at33
#check gap33
#check uncovered
#print axioms complete_check
#print axioms maps
#print axioms all_sizes
#print axioms from_lists
#print axioms at33
#print axioms gap33
#print axioms uncovered
