import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k320 : Index := .leaf [418393, 418394, 419352, 419353]
theorem k320Ok : Verified k320 := leaf (by decide +kernel)
def k324 : Index := .leaf [419354, 420440, 420441, 494859]
theorem k324Ok : Verified k324 := leaf (by decide +kernel)
def k328 : Index := .leaf [494867, 494875, 494883, 494923]
theorem k328Ok : Verified k328 := leaf (by decide +kernel)
def k332 : Index := .leaf [494931, 494939, 494987, 494995]
theorem k332Ok : Verified k332 := leaf (by decide +kernel)
def k336 : Index := .leaf [495051, 495059, 495067, 495123]
theorem k336Ok : Verified k336 := leaf (by decide +kernel)
def k340 : Index := .leaf [495131, 495843, 495947, 495955]
theorem k340Ok : Verified k340 := leaf (by decide +kernel)
def k344 : Index := .leaf [495963, 495971, 496011, 496019]
theorem k344Ok : Verified k344 := leaf (by decide +kernel)
def k348 : Index := .leaf [496027, 496035, 496083, 496851]
theorem k348Ok : Verified k348 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
