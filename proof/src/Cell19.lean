import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k608 : Index := .leaf [1174089, 1239569, 1239633, 1305177]
theorem k608Ok : Verified k608 := leaf (by decide +kernel)
def k612 : Index := .leaf [1366665, 1367689, 1368713, 1369737]
theorem k612Ok : Verified k612 := leaf (by decide +kernel)
def k616 : Index := .leaf [1432202, 1433226, 1434250, 1435274]
theorem k616Ok : Verified k616 := leaf (by decide +kernel)
def k620 : Index := .leaf [1498763, 1499787, 1500811]
theorem k620Ok : Verified k620 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
