import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k576 : Index := .leaf [1036506, 1036634, 1036698, 1037594]
theorem k576Ok : Verified k576 := leaf (by decide +kernel)
def k580 : Index := .leaf [1037722, 1037786, 1037850, 1038618]
theorem k580Ok : Verified k580 := leaf (by decide +kernel)
def k584 : Index := .leaf [1038682, 1038810, 1038874, 1039770]
theorem k584Ok : Verified k584 := leaf (by decide +kernel)
def k588 : Index := .leaf [1039898, 1040730, 1040794, 1040858]
theorem k588Ok : Verified k588 := leaf (by decide +kernel)
def k592 : Index := .leaf [1040986, 1041946, 1101083, 1101147]
theorem k592Ok : Verified k592 := leaf (by decide +kernel)
def k596 : Index := .leaf [1102043, 1102171, 1102235, 1103131]
theorem k596Ok : Verified k596 := leaf (by decide +kernel)
def k600 : Index := .leaf [1103259, 1103323, 1104155, 1104219]
theorem k600Ok : Verified k600 := leaf (by decide +kernel)
def k604 : Index := .leaf [1104347, 1105307, 1106395, 1174025]
theorem k604Ok : Verified k604 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
