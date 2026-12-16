import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k480 : Index := .leaf [773393, 773457, 773521, 774353]
theorem k480Ok : Verified k480 := leaf (by decide +kernel)
def k484 : Index := .leaf [774481, 774545, 774609, 775377]
theorem k484Ok : Verified k484 := leaf (by decide +kernel)
def k488 : Index := .leaf [775441, 775569, 775633, 776465]
theorem k488Ok : Verified k488 := leaf (by decide +kernel)
def k492 : Index := .leaf [776529, 776657, 776721, 776785]
theorem k492Ok : Verified k492 := leaf (by decide +kernel)
def k496 : Index := .leaf [777489, 777553, 777617, 777745]
theorem k496Ok : Verified k496 := leaf (by decide +kernel)
def k500 : Index := .leaf [777809, 778641, 778705, 778833]
theorem k500Ok : Verified k500 := leaf (by decide +kernel)
def k504 : Index := .leaf [779729, 779793, 838930, 838994]
theorem k504Ok : Verified k504 := leaf (by decide +kernel)
def k508 : Index := .leaf [839890, 840018, 840082, 840210]
theorem k508Ok : Verified k508 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
