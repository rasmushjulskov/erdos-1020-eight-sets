import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k288 : Index := .leaf [415002, 415003, 415128, 415129]
theorem k288Ok : Verified k288 := leaf (by decide +kernel)
def k292 : Index := .leaf [415130, 415131, 415192, 416088]
theorem k292Ok : Verified k292 := leaf (by decide +kernel)
def k296 : Index := .leaf [416089, 416090, 416091, 416216]
theorem k296Ok : Verified k296 := leaf (by decide +kernel)
def k300 : Index := .leaf [416217, 416218, 416219, 416280]
theorem k300Ok : Verified k300 := leaf (by decide +kernel)
def k304 : Index := .leaf [417112, 417113, 417176, 417177]
theorem k304Ok : Verified k304 := leaf (by decide +kernel)
def k308 : Index := .leaf [417178, 417179, 417304, 417305]
theorem k308Ok : Verified k308 := leaf (by decide +kernel)
def k312 : Index := .leaf [417306, 417307, 418200, 418264]
theorem k312Ok : Verified k312 := leaf (by decide +kernel)
def k316 : Index := .leaf [418265, 418266, 418267, 418392]
theorem k316Ok : Verified k316 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
