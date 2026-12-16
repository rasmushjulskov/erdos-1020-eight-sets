import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k384 : Index := .leaf [500363, 501203, 501211, 501259]
theorem k384Ok : Verified k384 := leaf (by decide +kernel)
def k388 : Index := .leaf [501267, 576777, 576905, 577737]
theorem k388Ok : Verified k388 := leaf (by decide +kernel)
def k392 : Index := .leaf [577865, 577929, 577993, 578761]
theorem k392Ok : Verified k392 := leaf (by decide +kernel)
def k396 : Index := .leaf [578825, 578953, 579017, 579081]
theorem k396Ok : Verified k396 := leaf (by decide +kernel)
def k400 : Index := .leaf [579849, 579913, 580041, 580105]
theorem k400Ok : Verified k400 := leaf (by decide +kernel)
def k404 : Index := .leaf [580169, 580937, 581001, 581129]
theorem k404Ok : Verified k404 := leaf (by decide +kernel)
def k408 : Index := .leaf [581193, 581897, 582025, 582089]
theorem k408Ok : Verified k408 := leaf (by decide +kernel)
def k412 : Index := .leaf [582217, 583113, 583177, 642314]
theorem k412Ok : Verified k412 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
