import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k512 : Index := .leaf [840978, 841106, 841170, 841234]
theorem k512Ok : Verified k512 := leaf (by decide +kernel)
def k516 : Index := .leaf [841938, 842002, 842066, 842194]
theorem k516Ok : Verified k516 := leaf (by decide +kernel)
def k520 : Index := .leaf [842258, 843026, 843090, 843154]
theorem k520Ok : Verified k520 := leaf (by decide +kernel)
def k524 : Index := .leaf [843282, 843346, 844178, 844242]
theorem k524Ok : Verified k524 := leaf (by decide +kernel)
def k528 : Index := .leaf [844370, 845266, 845330, 904467]
theorem k528Ok : Verified k528 := leaf (by decide +kernel)
def k532 : Index := .leaf [904531, 905427, 905555, 905619]
theorem k532Ok : Verified k532 := leaf (by decide +kernel)
def k536 : Index := .leaf [906451, 906515, 906643, 906707]
theorem k536Ok : Verified k536 := leaf (by decide +kernel)
def k540 : Index := .leaf [906771, 907475, 907539, 907603]
theorem k540Ok : Verified k540 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
