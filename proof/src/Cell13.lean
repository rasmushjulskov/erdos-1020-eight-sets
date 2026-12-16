import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k416 : Index := .leaf [642378, 642442, 642506, 642570]
theorem k416Ok : Verified k416 := leaf (by decide +kernel)
def k420 : Index := .leaf [643274, 643402, 643466, 643530]
theorem k420Ok : Verified k420 := leaf (by decide +kernel)
def k424 : Index := .leaf [643594, 643658, 644298, 644362]
theorem k424Ok : Verified k424 := leaf (by decide +kernel)
def k428 : Index := .leaf [644490, 644554, 644618, 644682]
theorem k428Ok : Verified k428 := leaf (by decide +kernel)
def k432 : Index := .leaf [645322, 645386, 645450, 645578]
theorem k432Ok : Verified k432 := leaf (by decide +kernel)
def k436 : Index := .leaf [645642, 645706, 646346, 646474]
theorem k436Ok : Verified k436 := leaf (by decide +kernel)
def k440 : Index := .leaf [646538, 646666, 646730, 647434]
theorem k440Ok : Verified k440 := leaf (by decide +kernel)
def k444 : Index := .leaf [647498, 647562, 647626, 647754]
theorem k444Ok : Verified k444 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
