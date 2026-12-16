import RankTransfer
import PresentResult
import AbsentResult

/-! Combine the two positions of the pivot in the seven-set proof. -/
namespace Erdos1020.Eight
open EMC.General.Critical EMC.U.Projection.Concrete

theorem seven_certified : FromFinset.SevenAt29 :=
  seven_of_split (fun g h => Four.Grid.Present.solve g h)
    (fun g h ext => Four.Grid.Absent.solve g h ext)

theorem bound_seven : Bound7 := Lower.seven (FromFinset.seven seven_certified)

end Erdos1020.Eight
#print axioms Four.Grid.Present.solve
#print axioms Four.Grid.Absent.solve
#print axioms Erdos1020.Eight.seven_certified
#print axioms Erdos1020.Eight.bound_seven
