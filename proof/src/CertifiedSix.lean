import RankTransfer
import Puntos25

/-! The exact restricted maximum in the six-uniform projection. -/
namespace Erdos1020.Eight
open EMC.General.Critical EMC.U.Projection.Concrete

theorem six_certified : FromFinset.SixAt25 :=
  six_of_value Four.result25.1

theorem bound_six : Bound6 := Lower.six (FromFinset.six six_certified)

end Erdos1020.Eight
#print axioms Four.result25
#print axioms Erdos1020.Eight.six_certified
#print axioms Erdos1020.Eight.bound_six
