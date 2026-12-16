import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k352 : Index := .leaf [496907, 496923, 496931, 497035]
theorem k352Ok : Verified k352 := leaf (by decide +kernel)
def k356 : Index := .leaf [497043, 497099, 497107, 497115]
theorem k356Ok : Verified k356 := leaf (by decide +kernel)
def k360 : Index := .leaf [497123, 497931, 497939, 497995]
theorem k360Ok : Verified k360 := leaf (by decide +kernel)
def k364 : Index := .leaf [498003, 498123, 498147, 498187]
theorem k364Ok : Verified k364 := leaf (by decide +kernel)
def k368 : Index := .leaf [498195, 498251, 498259, 499083]
theorem k368Ok : Verified k368 := leaf (by decide +kernel)
def k372 : Index := .leaf [499091, 499107, 499211, 499275]
theorem k372Ok : Verified k372 := leaf (by decide +kernel)
def k376 : Index := .leaf [499339, 500107, 500115, 500171]
theorem k376Ok : Verified k376 := leaf (by decide +kernel)
def k380 : Index := .leaf [500179, 500187, 500195, 500299]
theorem k380Ok : Verified k380 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
