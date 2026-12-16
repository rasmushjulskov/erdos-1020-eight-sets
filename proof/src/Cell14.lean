import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k448 : Index := .leaf [648586, 648650, 648714, 707851]
theorem k448Ok : Verified k448 := leaf (by decide +kernel)
def k452 : Index := .leaf [707915, 707979, 708043, 708811]
theorem k452Ok : Verified k452 := leaf (by decide +kernel)
def k456 : Index := .leaf [708939, 709003, 709899, 710027]
theorem k456Ok : Verified k456 := leaf (by decide +kernel)
def k460 : Index := .leaf [710091, 710155, 710219, 710859]
theorem k460Ok : Verified k460 := leaf (by decide +kernel)
def k464 : Index := .leaf [710923, 710987, 711115, 711179]
theorem k464Ok : Verified k464 := leaf (by decide +kernel)
def k468 : Index := .leaf [711243, 711947, 712011, 712075]
theorem k468Ok : Verified k468 := leaf (by decide +kernel)
def k472 : Index := .leaf [712203, 712267, 713035, 713099]
theorem k472Ok : Verified k472 := leaf (by decide +kernel)
def k476 : Index := .leaf [713163, 713291, 714187, 714251]
theorem k476Ok : Verified k476 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
