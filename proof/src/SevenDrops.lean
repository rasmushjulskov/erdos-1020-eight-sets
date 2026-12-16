import MapAssembly
import DeletingHuge002
import DeletingLarge012
import DeletingLarge044
import DeletingMedium017
import DeletingMedium018
import DeletingSmall000
import DeletingSmall001
import DeletingSmall045
import DeletingSmall046
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
def idsSevenDrops0 : List Nat := [770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788]
theorem listSevenDrops0 : idsSevenDrops0.all matchesMap = true :=
  (more (many c770) (more (many c771) (more (many c772) (more (many c773) (more (many c774) (more (many c775) (more (many c776) (more (many c777) (more (many c778) (more (many c779) (more (many c780) (more (many c781) (more (many c782) (more (many c783) (more (many c784) (more (many c785) (more (many c786) (more (many c787) (more (many c788) empty)))))))))))))))))))
def idsSevenDrops := idsSevenDrops0
theorem completeSevenDrops : idsSevenDrops.all matchesMap = true :=
  listSevenDrops0
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.completeSevenDrops
