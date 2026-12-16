import SliceGram

/-! An integer factorization indexed by intersection size. -/
namespace Erdos1020.Slice.Cross36
set_option maxHeartbeats 96000000
set_option maxRecDepth 16384
set_option Elab.async false

def wt : ℕ → ℤ := fun i => ([100000000,0,0,0,0,0,3473886231,0] : List ℤ)[i]?.getD 0

def rows : Factors := [
  (1060920646544453363095612416, fun i => ([-27,-16,-5,6,17,28,39,50,61,72] : List ℤ)[i]?.getD 0),
  (3107226864625231446522174529780176, fun i => ([-21168,3136,4655,-3126,-6722,7352,52581,142450,290444,510048] : List ℤ)[i]?.getD 0),
  (2559642581670814147521094640621497344, fun i => ([1512,-728,77,447,-488,-988,3297,19327,56672,127512] : List ℤ)[i]?.getD 0),
  (2242926712132208387454147526003647744, fun i => ([-2268,1792,-1253,342,1357,-3428,-2268,50512,251482,765072] : List ℤ)[i]?.getD 0),
  (4399578736309401360374243518699324416, fun i => ([1512,-1624,1855,-2091,1748,1672,-16359,36575,538384,2422728] : List ℤ)[i]?.getD 0),
  (32714633528173323668447004309937650000, fun i => ([-336,448,-679,1158,-2166,4104,-5187,-26334,403788,3230304] : List ℤ)[i]?.getD 0),
  (91718229796725460336984858735789056, fun i => ([2268,-3556,6545,-14229,36822,-114342,427329,-1865325,6864396,185338692] : List ℤ)[i]?.getD 0),
  (3061803621856119071002556271871279104, fun i => ([-63,112,-238,612,-1938,7752,-40698,298452,-3432198,82372752] : List ℤ)[i]?.getD 0) ]

theorem gram_cert : Certificate 33 9 7 wt 41613754641696 1496330037469751670310468588941312 878901402925 rows := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem sign : ∀ i : Fin 8, 0 ≤ wt i := by decide +kernel

end Erdos1020.Slice.Cross36
#print axioms Erdos1020.Slice.Cross36.gram_cert
