import BlockCost10Part4

namespace Erdos1020.Block.At41
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem piece8 : sectionSum fee 10 8 = 176406784 := by decide +kernel
theorem piece9 : sectionSum fee 10 9 = 0 := by decide +kernel
theorem piece10 : sectionSum fee 10 10 = 0 := by decide +kernel

end Erdos1020.Block.At41
#print axioms Erdos1020.Block.At41.piece10
