import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k192 : Index := .leaf [282833, 282834, 282835, 282960]
theorem k192Ok : Verified k192 := leaf (by decide +kernel)
def k196 : Index := .leaf [282961, 282962, 282963, 283024]
theorem k196Ok : Verified k196 := leaf (by decide +kernel)
def k200 : Index := .leaf [283920, 283921, 283922, 283923]
theorem k200Ok : Verified k200 := leaf (by decide +kernel)
def k204 : Index := .leaf [284048, 284049, 284050, 284051]
theorem k204Ok : Verified k204 := leaf (by decide +kernel)
def k208 : Index := .leaf [284112, 284944, 285008, 285009]
theorem k208Ok : Verified k208 := leaf (by decide +kernel)
def k212 : Index := .leaf [285010, 285011, 285136, 285137]
theorem k212Ok : Verified k212 := leaf (by decide +kernel)
def k216 : Index := .leaf [285138, 285139, 285200, 285201]
theorem k216Ok : Verified k216 := leaf (by decide +kernel)
def k220 : Index := .leaf [286032, 286033, 286034, 286096]
theorem k220Ok : Verified k220 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
