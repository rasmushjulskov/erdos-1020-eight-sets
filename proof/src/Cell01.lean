import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k32 : Index := .leaf [152841, 152842, 152843, 152968]
theorem k32Ok : Verified k32 := leaf (by decide +kernel)
def k36 : Index := .leaf [152969, 152970, 152971, 153032]
theorem k36Ok : Verified k36 := leaf (by decide +kernel)
def k40 : Index := .leaf [153033, 153034, 153035, 153864]
theorem k40Ok : Verified k40 := leaf (by decide +kernel)
def k44 : Index := .leaf [153865, 153866, 153928, 153929]
theorem k44Ok : Verified k44 := leaf (by decide +kernel)
def k48 : Index := .leaf [153930, 153931, 154056, 154057]
theorem k48Ok : Verified k48 := leaf (by decide +kernel)
def k52 : Index := .leaf [154058, 154059, 154120, 154121]
theorem k52Ok : Verified k52 := leaf (by decide +kernel)
def k56 : Index := .leaf [154122, 154952, 154953, 155016]
theorem k56Ok : Verified k56 := leaf (by decide +kernel)
def k60 : Index := .leaf [155017, 155018, 155019, 155144]
theorem k60Ok : Verified k60 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
