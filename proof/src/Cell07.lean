import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k224 : Index := .leaf [286097, 286098, 286099, 286224]
theorem k224Ok : Verified k224 := leaf (by decide +kernel)
def k228 : Index := .leaf [286225, 286226, 286227, 287120]
theorem k228Ok : Verified k228 := leaf (by decide +kernel)
def k232 : Index := .leaf [287184, 287185, 287186, 287187]
theorem k232Ok : Verified k232 := leaf (by decide +kernel)
def k236 : Index := .leaf [287312, 287313, 287314, 288272]
theorem k236Ok : Verified k236 := leaf (by decide +kernel)
def k240 : Index := .leaf [288273, 288274, 289360, 289361]
theorem k240Ok : Verified k240 := leaf (by decide +kernel)
def k244 : Index := .leaf [363810, 363874, 363938, 364770]
theorem k244Ok : Verified k244 := leaf (by decide +kernel)
def k248 : Index := .leaf [364898, 364962, 365834, 365842]
theorem k248Ok : Verified k248 := leaf (by decide +kernel)
def k252 : Index := .leaf [365858, 365986, 366858, 366922]
theorem k252Ok : Verified k252 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
