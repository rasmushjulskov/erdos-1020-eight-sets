import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k160 : Index := .leaf [237137, 237921, 237961, 237969]
theorem k160Ok : Verified k160 := leaf (by decide +kernel)
def k164 : Index := .leaf [237977, 237985, 238025, 238033]
theorem k164Ok : Verified k164 := leaf (by decide +kernel)
def k168 : Index := .leaf [238041, 238049, 238153, 238161]
theorem k168Ok : Verified k168 := leaf (by decide +kernel)
def k172 : Index := .leaf [238217, 238921, 238929, 238937]
theorem k172Ok : Verified k172 := leaf (by decide +kernel)
def k176 : Index := .leaf [238985, 238993, 239001, 239049]
theorem k176Ok : Verified k176 := leaf (by decide +kernel)
def k180 : Index := .leaf [239057, 239073, 239113, 239121]
theorem k180Ok : Verified k180 := leaf (by decide +kernel)
def k184 : Index := .leaf [239129, 239137, 239249, 280784]
theorem k184Ok : Verified k184 := leaf (by decide +kernel)
def k188 : Index := .leaf [281872, 281873, 281874, 282832]
theorem k188Ok : Verified k188 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
