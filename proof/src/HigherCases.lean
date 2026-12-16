import Beyond38
import Mathlib.Tactic.IntervalCases

/-! Sufficient population sizes from the two induction steps. No
minimality claim is made for either table. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 12800000
set_option maxRecDepth 8192
variable {n r : ℕ}

def ordinaryStart : ℕ → ℕ
  | 9 => 39
  | 10 => 45
  | 11 => 52
  | 12 => 58
  | 13 => 65
  | 14 => 71
  | 15 => 78
  | 16 => 85
  | 17 => 92
  | 18 => 100
  | 19 => 107
  | 20 => 114
  | 21 => 122
  | 22 => 129
  | 23 => 137
  | 24 => 145
  | 25 => 153
  | 26 => 160
  | 27 => 168
  | 28 => 177
  | 29 => 185
  | 30 => 193
  | 31 => 201
  | 32 => 210
  | 33 => 218
  | 34 => 227
  | 35 => 235
  | 36 => 244
  | 37 => 253
  | 38 => 261
  | _ => 0

def restrictedStart : ℕ → ℕ
  | 9 => 42
  | 10 => 48
  | 11 => 55
  | 12 => 62
  | 13 => 68
  | 14 => 75
  | 15 => 83
  | 16 => 90
  | 17 => 97
  | 18 => 104
  | 19 => 112
  | 20 => 119
  | 21 => 127
  | 22 => 135
  | 23 => 142
  | 24 => 150
  | 25 => 158
  | 26 => 166
  | 27 => 174
  | 28 => 183
  | 29 => 191
  | 30 => 199
  | 31 => 208
  | 32 => 216
  | 33 => 225
  | 34 => 233
  | 35 => 242
  | 36 => 251
  | 37 => 260
  | 38 => 269
  | _ => 0

theorem ordinaryRange (six : SixAt25) (seven : SevenAt29) (lo : 9 ≤ r)
    (hi : r ≤ 38) (hn : ordinaryStart r ≤ n) : StarResult n r := by
  interval_cases r
  · exact ordinary9 six seven hn
  · exact ordinary10 six seven hn
  · exact ordinary11 six seven hn
  · exact ordinary12 six seven hn
  · exact ordinary13 six seven hn
  · exact ordinary14 six seven hn
  · exact ordinary15 six seven hn
  · exact ordinary16 six seven hn
  · exact ordinary17 six seven hn
  · exact ordinary18 six seven hn
  · exact ordinary19 six seven hn
  · exact ordinary20 six seven hn
  · exact ordinary21 six seven hn
  · exact ordinary22 six seven hn
  · exact ordinary23 six seven hn
  · exact ordinary24 six seven hn
  · exact ordinary25 six seven hn
  · exact ordinary26 six seven hn
  · exact ordinary27 six seven hn
  · exact ordinary28 six seven hn
  · exact ordinary29 six seven hn
  · exact ordinary30 six seven hn
  · exact ordinary31 six seven hn
  · exact ordinary32 six seven hn
  · exact ordinary33 six seven hn
  · exact ordinary34 six seven hn
  · exact ordinary35 six seven hn
  · exact ordinary36 six seven hn
  · exact ordinary37 six seven hn
  · exact ordinary38 six seven hn
theorem restrictedRange (six : SixAt25) (seven : SevenAt29) (lo : 9 ≤ r)
    (hi : r ≤ 38) (hn : restrictedStart r ≤ n) : MixedResult n r := by
  interval_cases r
  · exact restricted9 six seven hn
  · exact restricted10 six seven hn
  · exact restricted11 six seven hn
  · exact restricted12 six seven hn
  · exact restricted13 six seven hn
  · exact restricted14 six seven hn
  · exact restricted15 six seven hn
  · exact restricted16 six seven hn
  · exact restricted17 six seven hn
  · exact restricted18 six seven hn
  · exact restricted19 six seven hn
  · exact restricted20 six seven hn
  · exact restricted21 six seven hn
  · exact restricted22 six seven hn
  · exact restricted23 six seven hn
  · exact restricted24 six seven hn
  · exact restricted25 six seven hn
  · exact restricted26 six seven hn
  · exact restricted27 six seven hn
  · exact restricted28 six seven hn
  · exact restricted29 six seven hn
  · exact restricted30 six seven hn
  · exact restricted31 six seven hn
  · exact restricted32 six seven hn
  · exact restricted33 six seven hn
  · exact restricted34 six seven hn
  · exact restricted35 six seven hn
  · exact restricted36 six seven hn
  · exact restricted37 six seven hn
  · exact restricted38 six seven hn
theorem upper37 (six : SixAt25) (seven : SevenAt29) : Claim 37 9 73628232 :=
  loose_bound (k:=8) (by decide) (bound9x37 six seven) (by decide +kernel) (by decide +kernel)

theorem upper38 (six : SixAt25) (seven : SevenAt29) : Claim 38 9 93302284 :=
  loose_bound (k:=8) (by decide) (bound9x38 six seven) (by decide +kernel) (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinaryRange
#print axioms Erdos1020.Exterior.restrictedRange
#print axioms Erdos1020.Exterior.upper37
#print axioms Erdos1020.Exterior.upper38
