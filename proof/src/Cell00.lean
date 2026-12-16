import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k0 : Index := .leaf [26248, 26249, 26250, 26251]
theorem k0Ok : Verified k0 := leaf (by decide +kernel)
def k4 : Index := .leaf [108745, 109001, 109017, 109065]
theorem k4Ok : Verified k4 := leaf (by decide +kernel)
def k8 : Index := .leaf [109073, 109081, 109089, 109129]
theorem k8Ok : Verified k8 := leaf (by decide +kernel)
def k12 : Index := .leaf [109137, 109153, 148680, 149704]
theorem k12Ok : Verified k12 := leaf (by decide +kernel)
def k16 : Index := .leaf [150792, 150793, 150794, 150856]
theorem k16Ok : Verified k16 := leaf (by decide +kernel)
def k20 : Index := .leaf [150857, 151752, 151753, 151754]
theorem k20Ok : Verified k20 := leaf (by decide +kernel)
def k24 : Index := .leaf [151755, 151880, 151881, 151882]
theorem k24Ok : Verified k24 := leaf (by decide +kernel)
def k28 : Index := .leaf [151883, 151945, 152776, 152840]
theorem k28Ok : Verified k28 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
