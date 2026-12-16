import UnionCount

/-! Literal matching tree. Every node and every leaf is checked
by kernel reduction with the generic results in UnionCount. -/
namespace EMC.General
open Cone
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

namespace Tree4

theorem branch0 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,2,8,15],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,4,15] [2,6,11,14] [3,8,10,13] [5,7,9,12] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch1 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,2,12,14],[1,7,11,13],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,11,15] [2,7,10,14] [3,8,9,13] [4,5,6,12] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch2 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,5,8,15],[1,7,11,13],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,13,15] [2,3,12,14] [4,9,10,11] [5,6,7,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch3 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,7,10,11],[1,7,11,13],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,13,15] [1,4,12,14] [3,6,10,11] [5,7,8,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch4 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,9,13],[1,7,11,13],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,13,15] [2,3,11,14] [4,7,10,12] [5,6,8,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch5 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,7,11,13],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,12,14] [1,5,8,15] [3,7,10,11] [4,6,9,13] (by decide +kernel)
    (branch1 sh nf)
    (branch2 sh nf)
    (branch3 sh nf)
    (branch4 sh nf)

theorem branch6 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,6,9,14],[3,5,9,14],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,12,15] [1,3,11,14] [4,9,10,13] [5,6,7,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch7 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,3,8,15],[3,5,9,14],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,11,15] [2,3,10,14] [4,8,9,13] [5,6,7,12] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch8 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,11,13],[3,5,9,14],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,13,15] [2,3,10,14] [4,8,9,12] [5,6,7,11] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch9 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,7,10,12],[3,5,9,14],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,9,15] [1,5,11,14] [2,7,10,13] [4,6,8,12] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch10 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,5,9,14],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,9,14] [1,3,8,15] [2,5,11,13] [4,7,10,12] (by decide +kernel)
    (branch6 sh nf)
    (branch7 sh nf)
    (branch8 sh nf)
    (branch9 sh nf)

theorem branch11 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,5,11,14],[4,6,10,12],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,14,15] [1,7,12,13] [3,9,10,11] [4,5,6,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch12 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,8,10,12],[4,6,10,12],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,14,15] [2,5,12,13] [3,7,10,11] [4,6,8,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch13 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,4,7,15],[4,6,10,12],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,14,15] [1,10,12,13] [3,8,9,11] [4,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch14 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,6,9,13],[4,6,10,12],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,14,15] [2,7,12,13] [3,8,10,11] [4,5,6,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch15 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,10,12],[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,11,14] [1,8,10,12] [2,4,7,15] [3,6,9,13] (by decide +kernel)
    (branch11 sh nf)
    (branch12 sh nf)
    (branch13 sh nf)
    (branch14 sh nf)

theorem branch16 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,4,10,15]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,8,15] [1,7,11,13] [3,5,9,14] [4,6,10,12] (by decide +kernel)
    (branch0 sh nf)
    (branch5 sh nf)
    (branch10 sh nf)
    (branch15 sh nf)

theorem branch17 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,1,11,15],[0,6,11,13],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,10,15] [1,4,11,12] [2,7,9,14] [3,5,8,13] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch18 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,10,13],[0,6,11,13],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,13,15] [2,5,9,14] [3,7,10,11] [4,6,8,12] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch19 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,6,8,14],[0,6,11,13],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,13,15] [1,3,11,14] [4,6,10,12] [5,7,8,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch20 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,7,9,12],[0,6,11,13],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,13,15] [1,5,10,14] [3,7,8,12] [4,6,9,11] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch21 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,6,11,13],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,11,15] [2,5,10,13] [3,6,8,14] [4,7,9,12] (by decide +kernel)
    (branch17 sh nf)
    (branch18 sh nf)
    (branch19 sh nf)
    (branch20 sh nf)

theorem branch22 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,3,7,15],[0,3,11,15],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,14,15] [1,11,12,13] [3,8,9,10] [4,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch23 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,11,13],[0,3,11,15],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,14,15] [1,8,12,13] [3,9,10,11] [4,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch24 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,3,11,15],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,9,14] [1,3,7,15] [2,5,11,13] [4,8,10,12] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch22 sh nf)
    (branch23 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch25 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,3,6,15],[1,5,8,14],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,12,14,15] [1,10,11,13] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch26 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,7,10,13],[1,5,8,14],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,11,14,15] [1,6,12,13] [2,8,9,10] [3,4,5,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch27 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,8,9,12],[1,5,8,14],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,11,14,15] [1,8,12,13] [2,7,9,10] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch28 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,5,8,14],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,11,14] [1,3,6,15] [2,7,10,13] [4,8,9,12] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch25 sh nf)
    (branch26 sh nf)
    (branch27 sh nf)

theorem branch29 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,3,13,15],[2,6,10,13],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,14,15] [2,4,12,13] [3,9,10,11] [5,6,7,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch30 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,8,10,11],[2,6,10,13],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,12,14,15] [1,5,11,13] [2,8,9,10] [3,4,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch31 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,9,12],[2,6,10,13],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,10,14,15] [1,4,12,13] [2,8,9,11] [3,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch32 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,6,10,13],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,13,15] [1,8,10,11] [2,5,7,14] [4,6,9,12] (by decide +kernel)
    (branch29 sh nf)
    (branch30 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch31 sh nf)

theorem branch33 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,5,12,15],[4,7,9,12],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,14,15] [1,9,12,13] [2,8,10,11] [4,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch34 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,8,10,11],[4,7,9,12],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,13,14,15] [1,7,11,12] [2,8,9,10] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch35 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,6,9,13],[4,7,9,12],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,12,14,15] [1,9,11,13] [2,7,8,10] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch36 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,7,9,12],[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,12,15] [1,8,10,11] [2,6,9,13] [3,4,7,14] (by decide +kernel)
    (branch33 sh nf)
    (branch34 sh nf)
    (branch35 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch37 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,4,9,15],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,11,15] [1,5,8,14] [2,6,10,13] [4,7,9,12] (by decide +kernel)
    (branch24 sh nf)
    (branch28 sh nf)
    (branch32 sh nf)
    (branch36 sh nf)

theorem branch38 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,2,13,15],[2,5,8,14],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,11,14] [1,3,8,15] [2,7,10,13] [5,6,9,12] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch39 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,4,8,14],[2,5,8,14],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,13,15] [1,2,7,14] [4,6,11,12] [5,8,9,10] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch40 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,7,12,14],[3,7,10,12],[2,5,8,14],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,14,15] [1,10,12,13] [2,8,9,11] [3,4,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch41 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,9,13],[3,7,10,12],[2,5,8,14],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,11,14,15] [1,4,12,13] [2,8,9,10] [3,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch42 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,7,10,12],[2,5,8,14],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,12,14] [1,3,10,15] [2,5,9,13] [4,6,8,11] (by decide +kernel)
    (branch40 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch41 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch43 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,4,9,15],[5,6,9,11],[2,5,8,14],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,12,14,15] [1,10,11,13] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch44 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,6,8,13],[5,6,9,11],[2,5,8,14],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,13,14,15] [1,10,11,12] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch45 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,5,10,12],[5,6,9,11],[2,5,8,14],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,12,14,15] [1,10,11,13] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch46 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[5,6,9,11],[2,5,8,14],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,11,14] [1,4,9,15] [2,6,8,13] [3,5,10,12] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch43 sh nf)
    (branch44 sh nf)
    (branch45 sh nf)

theorem branch47 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,8,14],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,13,15] [1,4,8,14] [3,7,10,12] [5,6,9,11] (by decide +kernel)
    (branch38 sh nf)
    (branch39 sh nf)
    (branch42 sh nf)
    (branch46 sh nf)

theorem branch48 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,3,12,15],[0,7,11,13],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,11,15] [1,6,10,14] [3,7,9,13] [4,5,8,12] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch49 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,5,10,13],[0,7,11,13],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,3,12,13] [2,9,10,11] [5,6,7,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch50 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,6,9,14],[0,7,11,13],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,14,15] [1,4,12,13] [2,8,10,11] [5,6,7,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch51 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,7,8,11],[0,7,11,13],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,3,12,13] [2,8,10,11] [5,6,7,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch52 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,7,11,13],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,12,15] [1,5,10,13] [2,6,9,14] [4,7,8,11] (by decide +kernel)
    (branch48 sh nf)
    (branch49 sh nf)
    (branch50 sh nf)
    (branch51 sh nf)

theorem branch53 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,7,11,14],[1,6,10,12],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,3,12,13] [2,7,10,11] [5,6,8,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch54 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,2,10,15],[1,6,10,12],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,11,14,15] [1,4,12,13] [2,8,9,10] [3,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch55 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,5,9,13],[1,6,10,12],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,9,14,15] [1,4,12,13] [2,7,10,11] [3,5,6,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch56 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,8,12],[1,6,10,12],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,10,14,15] [1,4,12,13] [2,8,9,11] [3,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch57 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,6,10,12],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,11,14] [1,2,10,15] [3,5,9,13] [4,6,8,12] (by decide +kernel)
    (branch53 sh nf)
    (branch54 sh nf)
    (branch55 sh nf)
    (branch56 sh nf)

theorem branch58 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,5,12,15],[2,4,9,15],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,13,15] [2,6,10,12] [3,5,8,14] [4,7,9,11] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch59 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,3,10,14],[2,4,9,15],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,8,14,15] [1,5,12,13] [2,7,10,11] [3,4,6,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch60 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,6,9,13],[2,4,9,15],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,14,15] [1,2,12,13] [4,6,9,11] [5,7,8,10] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch61 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,7,8,11],[2,4,9,15],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,14,15] [1,6,10,13] [2,7,9,11] [4,5,8,12] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch62 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,4,9,15],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,12,15] [1,3,10,14] [2,6,9,13] [4,7,8,11] (by decide +kernel)
    (branch58 sh nf)
    (branch59 sh nf)
    (branch60 sh nf)
    (branch61 sh nf)

theorem branch63 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,7,12,14],[3,5,8,14],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,13,15] [1,2,12,14] [4,7,9,10] [5,6,8,11] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch64 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,3,10,15],[3,5,8,14],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,14,15] [1,4,12,13] [2,8,10,11] [3,5,6,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch65 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,9,13],[3,5,8,14],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,8,14,15] [1,4,12,13] [2,7,10,11] [3,5,6,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch66 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,8,11],[3,5,8,14],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,5,11,13] [2,6,10,12] [3,7,8,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch67 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,5,8,14],[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,12,14] [1,3,10,15] [2,5,9,13] [4,6,8,11] (by decide +kernel)
    (branch63 sh nf)
    (branch64 sh nf)
    (branch65 sh nf)
    (branch66 sh nf)

theorem branch68 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,7,10,12],[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,11,13] [1,6,10,12] [2,4,9,15] [3,5,8,14] (by decide +kernel)
    (branch52 sh nf)
    (branch57 sh nf)
    (branch62 sh nf)
    (branch67 sh nf)

theorem branch69 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,5,11,14]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,11,13] [1,4,9,15] [2,5,8,14] [3,7,10,12] (by decide +kernel)
    (branch21 sh nf)
    (branch37 sh nf)
    (branch47 sh nf)
    (branch68 sh nf)

theorem branch70 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,7,10,12],[0,3,13,15],[0,7,11,13],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,14,15] [1,6,12,13] [3,9,10,11] [4,5,7,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch71 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,3,13,15],[0,7,11,13],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,9,15] [1,7,10,12] [2,4,11,13] [3,5,8,14] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (branch70 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch72 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,7,9,11],[0,7,11,13],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,7,8,9] [2,6,12,13] [3,5,10,11] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch73 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,10,14],[0,7,11,13],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,13,15] [1,2,12,14] [4,6,10,11] [5,7,8,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch74 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,8,12],[0,7,11,13],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,13,15] [1,5,12,14] [2,6,10,11] [3,7,8,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch75 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,7,11,13],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,13,15] [1,7,9,11] [2,5,10,14] [4,6,8,12] (by decide +kernel)
    (branch71 sh nf)
    (branch72 sh nf)
    (branch73 sh nf)
    (branch74 sh nf)

theorem branch76 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,7,10,14],[0,3,13,15],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,13,15] [1,6,12,14] [3,9,10,11] [4,5,7,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch77 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,5,11,13],[0,3,13,15],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,14,15] [1,4,12,13] [3,9,10,11] [5,6,7,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch78 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,3,8,15],[0,3,13,15],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,1,13,15] [2,5,12,14] [3,9,10,11] [4,6,7,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch79 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,9,12],[0,3,13,15],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,14,15] [1,10,12,13] [3,8,9,11] [4,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch80 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,3,13,15],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,10,14] [1,5,11,13] [2,3,8,15] [4,6,9,12] (by decide +kernel)
    (branch76 sh nf)
    (branch77 sh nf)
    (branch78 sh nf)
    (branch79 sh nf)

theorem branch81 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,7,10,15],[1,7,10,12],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,6,12,13] [2,8,10,11] [3,5,7,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch82 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,3,12,14],[1,7,10,12],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,12,14,15] [1,6,11,13] [2,8,9,10] [3,4,5,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch83 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,7,10,12],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,10,15] [1,3,12,14] [2,5,9,13] [4,6,8,11] (by decide +kernel)
    (branch81 sh nf)
    (branch82 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch84 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,4,13,15],[2,5,8,14],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,2,14,15] [1,7,12,13] [3,9,10,11] [4,5,6,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch85 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,2,12,14],[2,5,8,14],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,11,14,15] [1,6,12,13] [2,8,9,10] [3,4,5,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch86 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,7,9,11],[2,5,8,14],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,11,14,15] [1,9,12,13] [2,7,8,10] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch87 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[5,6,8,10],[2,5,8,14],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,10,14,15] [1,8,12,13] [2,7,9,11] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch88 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,8,14],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,13,15] [1,2,12,14] [3,7,9,11] [5,6,8,10] (by decide +kernel)
    (branch84 sh nf)
    (branch85 sh nf)
    (branch86 sh nf)
    (branch87 sh nf)

theorem branch89 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,9,10,14],[4,6,9,11],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,14,15] [1,8,12,13] [2,9,10,11] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch90 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,5,11,13],[4,6,9,11],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,13,14,15] [1,10,11,12] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch91 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,4,8,15],[4,6,9,11],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,12,14,15] [1,10,11,13] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch92 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,6,7,12],[4,6,9,11],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,13,14,15] [1,10,11,12] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch93 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,9,11],[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,9,10,14] [1,5,11,13] [2,4,8,15] [3,6,7,12] (by decide +kernel)
    (branch89 sh nf)
    (branch90 sh nf)
    (branch91 sh nf)
    (branch92 sh nf)

theorem branch94 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,5,10,15],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,13,15] [1,7,10,12] [2,5,8,14] [4,6,9,11] (by decide +kernel)
    (branch80 sh nf)
    (branch83 sh nf)
    (branch88 sh nf)
    (branch93 sh nf)

theorem branch95 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,5,13,15],[2,4,9,14],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,10,15] [1,3,12,14] [2,5,8,13] [4,7,9,11] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch96 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,3,12,14],[2,4,9,14],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,13,15] [1,3,10,14] [2,7,9,12] [4,6,8,11] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch97 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,7,9,10],[2,4,9,14],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,14,15] [1,8,12,13] [2,4,10,11] [3,5,7,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch98 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,8,11],[2,4,9,14],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,14,15] [1,7,12,13] [2,4,10,11] [3,6,8,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch99 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,4,9,14],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,13,15] [1,3,12,14] [2,7,9,10] [4,6,8,11] (by decide +kernel)
    (branch95 sh nf)
    (branch96 sh nf)
    (branch97 sh nf)
    (branch98 sh nf)

theorem branch100 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,7,11,13],[0,8,12,14],[3,6,8,12],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,14,15] [1,6,12,13] [2,8,10,11] [3,4,7,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch101 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,5,12,14],[0,8,12,14],[3,6,8,12],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,5,12,13] [2,8,10,11] [3,6,7,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch102 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,4,10,15],[0,8,12,14],[3,6,8,12],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,14,15] [1,7,12,13] [2,9,10,11] [3,4,5,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch103 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,6,8,9],[0,8,12,14],[3,6,8,12],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,14,15] [1,7,12,13] [2,5,10,11] [3,4,8,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch104 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,8,12,14],[3,6,8,12],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,11,13] [1,5,12,14] [2,4,10,15] [3,6,8,9] (by decide +kernel)
    (branch100 sh nf)
    (branch101 sh nf)
    (branch102 sh nf)
    (branch103 sh nf)

theorem branch105 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,9,14],[1,6,11,13],[3,6,8,12],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,13,14,15] [1,10,11,12] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch106 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,7,10],[1,6,11,13],[3,6,8,12],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,12,14,15] [1,5,11,13] [2,8,9,10] [3,4,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch107 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,6,11,13],[3,6,8,12],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,8,11,13] [1,3,12,15] [2,5,9,14] [4,6,7,10] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch105 sh nf)
    (branch106 sh nf)

theorem branch108 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,4,7,15],[3,6,8,12],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,7,12,13] [2,5,10,11] [3,6,8,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch109 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,5,9,10],[3,6,8,12],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,13,15] [1,8,11,12] [2,4,9,14] [3,5,6,10] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch110 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,6,8,12],[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,8,12,14] [1,6,11,13] [2,4,7,15] [3,5,9,10] (by decide +kernel)
    (branch104 sh nf)
    (branch107 sh nf)
    (branch108 sh nf)
    (branch109 sh nf)

theorem branch111 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,7,8,13]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,11,13] [1,5,10,15] [2,4,9,14] [3,6,8,12] (by decide +kernel)
    (branch75 sh nf)
    (branch94 sh nf)
    (branch99 sh nf)
    (branch110 sh nf)

theorem branch112 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,4,12,15],[0,6,11,14],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,14,15] [1,11,12,13] [2,8,9,10] [4,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch113 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,7,9,13],[0,6,11,14],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,14,15] [1,4,12,13] [2,9,10,11] [3,6,7,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch114 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,10,14],[0,6,11,14],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,8,12,13] [2,9,10,11] [3,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch115 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,6,11,14],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,12,15] [1,7,9,13] [2,5,10,14] [3,6,8,11] (by decide +kernel)
    (branch112 sh nf)
    (branch113 sh nf)
    (branch114 sh nf)
    (fun h => close sh h (by decide +kernel))

theorem branch116 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,10,14],[1,7,10,13],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,5,12,13] [2,9,10,11] [3,6,7,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch117 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,8,11],[1,7,10,13],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,14,15] [1,4,12,13] [2,8,10,11] [3,6,7,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch118 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,7,10,13],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,9,13] [1,3,12,15] [2,5,10,14] [4,6,8,11] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (branch116 sh nf)
    (branch117 sh nf)

theorem branch119 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,9,11,12],[2,4,9,15],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,14,15] [1,8,12,13] [2,9,10,11] [3,4,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch120 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,8,10,13],[2,4,9,15],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,14,15] [1,7,12,13] [2,9,10,11] [3,4,6,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch121 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,4,6,15],[2,4,9,15],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,14,15] [1,11,12,13] [2,8,9,10] [3,4,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch122 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,5,7,14],[2,4,9,15],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,11,12,13] [2,8,9,10] [3,5,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch123 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,4,9,15],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,9,11,12] [1,8,10,13] [2,4,6,15] [3,5,7,14] (by decide +kernel)
    (branch119 sh nf)
    (branch120 sh nf)
    (branch121 sh nf)
    (branch122 sh nf)

theorem branch124 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,5,8,12],[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,3,12,15] [1,8,9,14] [2,5,11,13] [4,6,7,10] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch125 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,6,12,15],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,11,14] [1,7,10,13] [2,4,9,15] [3,5,8,12] (by decide +kernel)
    (branch115 sh nf)
    (branch118 sh nf)
    (branch123 sh nf)
    (branch124 sh nf)

theorem branch126 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,6,11,13],[0,8,11,13],[1,7,9,14],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,14,15] [1,4,12,13] [2,9,10,11] [3,6,7,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch127 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,8,11,13],[1,7,9,14],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,11,13] [1,4,12,15] [2,5,9,14] [3,7,8,10] (by decide +kernel)
    (branch126 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch128 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,6,10,12],[1,7,9,14],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,11,15] [1,4,12,14] [2,5,9,13] [3,7,8,10] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch129 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,6,12,15],[2,4,9,15],[1,7,9,14],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,14,15] [1,11,12,13] [2,8,9,10] [3,4,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch130 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,4,11,14],[2,4,9,15],[1,7,9,14],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,12,14,15] [1,10,11,13] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch131 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,5,8,13],[2,4,9,15],[1,7,9,14],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,12,14,15] [1,10,11,13] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch132 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,4,9,15],[1,7,9,14],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,12,15] [1,4,11,14] [2,7,9,10] [3,5,8,13] (by decide +kernel)
    (branch129 sh nf)
    (branch130 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch131 sh nf)

theorem branch133 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,7,12,14],[3,5,7,14],[1,7,9,14],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,14,15] [1,10,12,13] [2,8,9,11] [3,4,5,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch134 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,5,7,14],[1,7,9,14],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,12,14] [1,4,11,15] [2,5,9,13] [3,6,8,10] (by decide +kernel)
    (branch133 sh nf)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch135 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,7,9,14],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,8,11,13] [1,6,10,12] [2,4,9,15] [3,5,7,14] (by decide +kernel)
    (branch127 sh nf)
    (branch128 sh nf)
    (branch132 sh nf)
    (branch134 sh nf)

theorem branch136 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,5,12,15],[0,9,12,13],[2,5,10,13],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,7,12,13] [2,9,10,11] [3,5,6,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch137 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,3,13,14],[0,9,12,13],[2,5,10,13],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,14,15] [1,7,12,13] [2,9,10,11] [3,4,5,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch138 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,7,9,10],[0,9,12,13],[2,5,10,13],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,8,14,15] [1,7,12,13] [2,6,10,11] [3,4,5,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch139 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[4,6,8,11],[0,9,12,13],[2,5,10,13],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,14,15] [1,8,12,13] [2,6,10,11] [3,4,5,9] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch140 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,9,12,13],[2,5,10,13],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,12,15] [1,3,13,14] [2,7,9,10] [4,6,8,11] (by decide +kernel)
    (branch136 sh nf)
    (branch137 sh nf)
    (branch138 sh nf)
    (branch139 sh nf)

theorem branch141 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[1,6,10,14],[2,5,10,13],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,8,12,13] [1,3,11,15] [2,4,9,14] [5,6,7,10] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch142 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,4,7,15],[2,5,10,13],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,14,15] [1,7,12,13] [2,5,9,11] [3,6,8,10] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch143 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,5,8,11],[2,5,10,13],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,7,14,15] [1,9,12,13] [2,4,10,11] [3,5,6,8] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch144 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,10,13],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,9,12,13] [1,6,10,14] [2,4,7,15] [3,5,8,11] (by decide +kernel)
    (branch140 sh nf)
    (branch141 sh nf)
    (branch142 sh nf)
    (branch143 sh nf)

theorem branch145 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[0,8,12,15],[3,4,8,11],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,5,14,15] [1,9,12,13] [2,8,10,11] [3,4,6,7] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch146 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[2,5,10,13],[3,4,8,11],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,13,14,15] [1,10,11,12] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch147 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,4,6,9],[3,4,8,11],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,11,14,15] [1,10,12,13] [2,7,8,9] [3,4,5,6] (by decide +kernel)
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))
    (fun h => close sh h (by decide +kernel))

theorem branch148 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,4,8,11],[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,8,12,15] [1,7,11,14] [2,5,10,13] [3,4,6,9] (by decide +kernel)
    (branch145 sh nf)
    (fun h => close sh h (by decide +kernel))
    (branch146 sh nf)
    (branch147 sh nf)

theorem branch149 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F [[3,6,9,12]]) : size 4 F ≤ B 17 4 :=
  node nf h [0,6,12,15] [1,7,9,14] [2,5,10,13] [3,4,8,11] (by decide +kernel)
    (branch125 sh nf)
    (branch135 sh nf)
    (branch144 sh nf)
    (branch148 sh nf)

theorem branch150 {F : Fam 17} (sh : Shifted 4 F) (nf : Free 4 F)
    (h : Exclusions 4 F []) : size 4 F ≤ B 17 4 :=
  node nf h [0,4,10,15] [1,5,11,14] [2,7,8,13] [3,6,9,12] (by decide +kernel)
    (branch16 sh nf)
    (branch69 sh nf)
    (branch111 sh nf)
    (branch149 sh nf)

end Tree4

theorem start4 : ShiftedUpper 17 4 := by
  intro F sh nf
  exact Tree4.branch150 sh nf (by intro e he; contradiction)

end EMC.General
