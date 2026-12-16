import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k544 : Index := .leaf [907731, 907859, 908627, 908691]
theorem k544Ok : Verified k544 := leaf (by decide +kernel)
def k548 : Index := .leaf [908819, 908883, 909779, 909907]
theorem k548Ok : Verified k548 := leaf (by decide +kernel)
def k552 : Index := .leaf [970009, 970073, 970969, 971097]
theorem k552Ok : Verified k552 := leaf (by decide +kernel)
def k556 : Index := .leaf [971161, 972057, 972185, 973081]
theorem k556Ok : Verified k556 := leaf (by decide +kernel)
def k560 : Index := .leaf [973145, 973273, 973337, 973401]
theorem k560Ok : Verified k560 := leaf (by decide +kernel)
def k564 : Index := .leaf [974169, 974233, 974361, 974425]
theorem k564Ok : Verified k564 := leaf (by decide +kernel)
def k568 : Index := .leaf [975257, 975321, 975449, 976281]
theorem k568Ok : Verified k568 := leaf (by decide +kernel)
def k572 : Index := .leaf [976345, 976409, 1035546, 1035610]
theorem k572Ok : Verified k572 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
