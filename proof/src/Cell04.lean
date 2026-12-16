import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k128 : Index := .leaf [235785, 235793, 235801, 235809]
theorem k128Ok : Verified k128 := leaf (by decide +kernel)
def k132 : Index := .leaf [235849, 235857, 235865, 235873]
theorem k132Ok : Verified k132 := leaf (by decide +kernel)
def k136 : Index := .leaf [235977, 235985, 235993, 236001]
theorem k136Ok : Verified k136 := leaf (by decide +kernel)
def k140 : Index := .leaf [236041, 236049, 236057, 236105]
theorem k140Ok : Verified k140 := leaf (by decide +kernel)
def k144 : Index := .leaf [236113, 236169, 236817, 236873]
theorem k144Ok : Verified k144 := leaf (by decide +kernel)
def k148 : Index := .leaf [236881, 236889, 236897, 236937]
theorem k148Ok : Verified k148 := leaf (by decide +kernel)
def k152 : Index := .leaf [236945, 236953, 236961, 237065]
theorem k152Ok : Verified k152 := leaf (by decide +kernel)
def k156 : Index := .leaf [237073, 237081, 237089, 237129]
theorem k156Ok : Verified k156 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
