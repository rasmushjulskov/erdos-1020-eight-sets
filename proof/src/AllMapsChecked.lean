import FirstHalf
import SimpleMaps
import SevenDrops
import SevenFirst
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 190000000
set_option maxRecDepth 150000
set_option Elab.async false
def checklist := ((idsFirstHalf ++ idsSimpleMaps) ++ (idsSevenDrops ++ idsSevenFirst))
theorem exact_list : checklist = Reuse.outstanding := by
  apply beq_iff_eq.mp
  decide +kernel

theorem complete_check : Reuse.checkRest = true := by
  unfold Reuse.checkRest
  rw [← exact_list]
  exact (join (join completeFirstHalf completeSimpleMaps) (join completeSevenDrops completeSevenFirst))
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.exact_list
#print axioms EMC.U.Projection.Concrete.Blocks.complete_check
