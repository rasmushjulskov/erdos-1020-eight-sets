import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k256 : Index := .leaf [366930, 366946, 367050, 367074]
theorem k256Ok : Verified k256 := leaf (by decide +kernel)
def k260 : Index := .leaf [367946, 368010, 368018, 368026]
theorem k260Ok : Verified k260 := leaf (by decide +kernel)
def k264 : Index := .leaf [368034, 368138, 368162, 368914]
theorem k264Ok : Verified k264 := leaf (by decide +kernel)
def k268 : Index := .leaf [369034, 369122, 369298, 370186]
theorem k268Ok : Verified k268 := leaf (by decide +kernel)
def k272 : Index := .leaf [370210, 370322, 411864, 412952]
theorem k272Ok : Verified k272 := leaf (by decide +kernel)
def k276 : Index := .leaf [412953, 412954, 412955, 413912]
theorem k276Ok : Verified k276 := leaf (by decide +kernel)
def k280 : Index := .leaf [413913, 413914, 413915, 414040]
theorem k280Ok : Verified k280 := leaf (by decide +kernel)
def k284 : Index := .leaf [414041, 414042, 415000, 415001]
theorem k284Ok : Verified k284 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
