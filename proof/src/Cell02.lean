import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k64 : Index := .leaf [155145, 155146, 155147, 155208]
theorem k64Ok : Verified k64 := leaf (by decide +kernel)
def k68 : Index := .leaf [155209, 156040, 156041, 156104]
theorem k68Ok : Verified k68 := leaf (by decide +kernel)
def k72 : Index := .leaf [156105, 156106, 156107, 156232]
theorem k72Ok : Verified k72 := leaf (by decide +kernel)
def k76 : Index := .leaf [156233, 156234, 156235, 157128]
theorem k76Ok : Verified k76 := leaf (by decide +kernel)
def k80 : Index := .leaf [157192, 157193, 157194, 158280]
theorem k80Ok : Verified k80 := leaf (by decide +kernel)
def k84 : Index := .leaf [158281, 232457, 232521, 232585]
theorem k84Ok : Verified k84 := leaf (by decide +kernel)
def k88 : Index := .leaf [232713, 232721, 232729, 232737]
theorem k88Ok : Verified k88 := leaf (by decide +kernel)
def k92 : Index := .leaf [232777, 232785, 232793, 232801]
theorem k92Ok : Verified k92 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
