import TileIndex
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 140000000
set_option maxRecDepth 150000
set_option Elab.async false
def k96 : Index := .leaf [232841, 232849, 232921, 233481]
theorem k96Ok : Verified k96 := leaf (by decide +kernel)
def k100 : Index := .leaf [233609, 233681, 233697, 233801]
theorem k100Ok : Verified k100 := leaf (by decide +kernel)
def k104 : Index := .leaf [233809, 233817, 233825, 233865]
theorem k104Ok : Verified k104 := leaf (by decide +kernel)
def k108 : Index := .leaf [233873, 233881, 233889, 233929]
theorem k108Ok : Verified k108 := leaf (by decide +kernel)
def k112 : Index := .leaf [233937, 234721, 234761, 234769]
theorem k112Ok : Verified k112 := leaf (by decide +kernel)
def k116 : Index := .leaf [234777, 234785, 234889, 234897]
theorem k116Ok : Verified k116 := leaf (by decide +kernel)
def k120 : Index := .leaf [234905, 234913, 234953, 234961]
theorem k120Ok : Verified k120 := leaf (by decide +kernel)
def k124 : Index := .leaf [234969, 234977, 235017, 235745]
theorem k124Ok : Verified k124 := leaf (by decide +kernel)
end EMC.U.Cuts.ProductAxis
