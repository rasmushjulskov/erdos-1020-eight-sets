import BlockCost13Data

namespace Erdos1020.Block.At53
open Four Finset
set_option maxHeartbeats 128000000
set_option maxRecDepth 65536

theorem piece0 : sectionSum fee 13 0 = 44596220 := by decide +kernel
theorem piece1 : sectionSum fee 13 1 = 9344688578022 := by decide +kernel
theorem piece2 : sectionSum fee 13 2 = 855068094990748 := by decide +kernel
theorem piece3 : sectionSum fee 13 3 = 3963447712582728 := by decide +kernel

end Erdos1020.Block.At53
#print axioms Erdos1020.Block.At53.piece3
