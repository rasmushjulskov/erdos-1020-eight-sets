import LinkProof
import P1HighTranspose
import P1LowTranspose
import Q1HighTranspose
import Q1LowTranspose
import Q0HighTranspose
import Q0LowTranspose

/-! The two rank bounds and Witnesses remain explicit hypotheses. -/
namespace EMC.U.Assembly
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
open General.Critical

theorem transposed : Transposes :=
  ⟨Cuts.Account.P1High.transposed,Cuts.Account.P1Low.transposed,
   Cuts.Account.Q1High.transposed,Cuts.Account.Q1Low.transposed,
   Cuts.Account.Q0High.transposed,Cuts.Account.Q0Low.transposed⟩

theorem gap (six : Bound6) (seven : Bound7) (w : Witnesses) : Leaves.Gap33 :=
  fun _ sh nf ext => shifted_exterior (w.close transposed (ranks_iff.mpr ⟨six,seven⟩)) sh nf ext

theorem all_sizes (six : Bound6) (seven : Bound7) (w : Witnesses) :
    ∀ n, Sets.Classified n := (gap six seven w).classify

theorem deficit (six : Bound6) (seven : Bound7) (w : Witnesses)
    {n : Nat} (hn : 33 ≤ n) {F : Sets.System n}
    (hu : Sets.Uniform F) (nf : Sets.NoMatching F) (nc : ¬Sets.ThreeCover F) :
    Sets.cardinal F + min (binom (n-18) 7) (474 + (n-33)*71510) ≤ General.B n 8 :=
  Sets.gap_all (gap six seven w) hn hu nf nc

end EMC.U.Assembly
#print EMC.General.Critical.Bound6
#print EMC.General.Critical.Bound7
#print EMC.U.Assembly.Witnesses
#print EMC.U.Assembly.PhysicalRows
#print EMC.U.Assembly.Lifts
#print EMC.U.Assembly.Services
#print EMC.U.Cuts.ManyAxes
#print EMC.U.Cuts.SingleAxis.Many
#check EMC.U.Assembly.gap
#check EMC.U.Assembly.all_sizes
#check EMC.U.Assembly.deficit
#print axioms EMC.U.Assembly.sixRoutes
#print axioms EMC.U.Assembly.transposed
#print axioms EMC.U.Assembly.gap
#print axioms EMC.U.Assembly.all_sizes
#print axioms EMC.U.Assembly.deficit
