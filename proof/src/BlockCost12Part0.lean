import BlockCost12Data

namespace Erdos1020.Block.At49
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem piece0 : sectionSum fee 12 0 = 102562 := by decide +kernel
theorem piece1 : sectionSum fee 12 1 = 958947153510 := by decide +kernel
theorem piece2 : sectionSum fee 12 2 = 115259806410650 := by decide +kernel
theorem piece3 : sectionSum fee 12 3 = 547575472111366 := by decide +kernel
theorem piece4 : sectionSum fee 12 4 = 1155589064698266 := by decide +kernel

end Erdos1020.Block.At49
#print axioms Erdos1020.Block.At49.piece4
