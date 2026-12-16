import CertifiedSix
import CertifiedSeven

/-! Both finite inputs to the eight-set proof follow from the imported
proofs. The statements below expose the axioms of the full chain. -/
namespace Erdos1020.Eight
open EMC.General.Critical

theorem ranks : Bound6 ∧ Bound7 := ⟨bound_six,bound_seven⟩
end Erdos1020.Eight
#print axioms Four.result25
#print axioms Four.Grid.Present.solve
#print axioms Four.Grid.Absent.solve
#print axioms Erdos1020.Eight.six_certified
#print axioms Erdos1020.Eight.seven_certified
#print axioms Erdos1020.Eight.ranks
