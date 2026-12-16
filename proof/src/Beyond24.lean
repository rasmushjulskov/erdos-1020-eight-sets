import Beyond23

/-! Explicit numerical deductions at rank 24. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound24x96 : ManyGap 96 24 4371376473402782624430 :=
  at_boundary (r:=24) (by decide) (by decide +kernel)

theorem bound24x97 (six : SixAt25) (seven : SevenAt29) : ManyGap 97 24 5463894896787844710816 :=
  advance (k:=21) (by decide) (bound24x96) (bound23x96 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x98 (six : SixAt25) (seven : SevenAt29) : ManyGap 98 24 6796653616110575550923 :=
  advance (k:=21) (by decide) (bound24x97 six seven) (bound23x97 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x99 (six : SixAt25) (seven : SevenAt29) : ManyGap 99 24 8415244590474285662057 :=
  advance (k:=21) (by decide) (bound24x98 six seven) (bound23x98 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x100 (six : SixAt25) (seven : SevenAt29) : ManyGap 100 24 10372478222555683237607 :=
  advance (k:=21) (by decide) (bound24x99 six seven) (bound23x99 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x101 (six : SixAt25) (seven : SevenAt29) : ManyGap 101 24 12729258631914207535145 :=
  advance (k:=21) (by decide) (bound24x100 six seven) (bound23x100 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x102 (six : SixAt25) (seven : SevenAt29) : ManyGap 102 24 15555514044300376114385 :=
  advance (k:=21) (by decide) (bound24x101 six seven) (bound23x101 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x103 (six : SixAt25) (seven : SevenAt29) : ManyGap 103 24 18931174472171148579793 :=
  advance (k:=21) (by decide) (bound24x102 six seven) (bound23x102 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x104 (six : SixAt25) (seven : SevenAt29) : ManyGap 104 24 22947185336542242995948 :=
  advance (k:=21) (by decide) (bound24x103 six seven) (bound23x103 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x105 (six : SixAt25) (seven : SevenAt29) : ManyGap 105 24 27706541348493208272358 :=
  advance (k:=21) (by decide) (bound24x104 six seven) (bound23x104 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x106 (six : SixAt25) (seven : SevenAt29) : ManyGap 106 24 33325319746873511172564 :=
  advance (k:=21) (by decide) (bound24x105 six seven) (bound23x105 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x107 (six : SixAt25) (seven : SevenAt29) : ManyGap 107 24 39933686969557386121518 :=
  advance (k:=21) (by decide) (bound24x106 six seven) (bound23x106 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x108 (six : SixAt25) (seven : SevenAt29) : ManyGap 108 24 47676846708602471971950 :=
  advance (k:=21) (by decide) (bound24x107 six seven) (bound23x107 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x109 (six : SixAt25) (seven : SevenAt29) : ManyGap 109 24 56715889841234917402983 :=
  advance (k:=21) (by decide) (bound24x108 six seven) (bound23x108 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x110 (six : SixAt25) (seven : SevenAt29) : ManyGap 110 24 67228497673999776529191 :=
  advance (k:=21) (by decide) (bound24x109 six seven) (bound23x109 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x111 (six : SixAt25) (seven : SevenAt29) : ManyGap 111 24 79409438974092455048015 :=
  advance (k:=21) (by decide) (bound24x110 six seven) (bound23x110 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x112 (six : SixAt25) (seven : SevenAt29) : ManyGap 112 24 93470788021537588526272 :=
  advance (k:=21) (by decide) (bound24x111 six seven) (bound23x111 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x113 (six : SixAt25) (seven : SevenAt29) : ManyGap 113 24 109641788996358038678616 :=
  advance (k:=21) (by decide) (bound24x112 six seven) (bound23x112 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x114 (six : SixAt25) (seven : SevenAt29) : ManyGap 114 24 128168284399442772347596 :=
  advance (k:=21) (by decide) (bound24x113 six seven) (bound23x113 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x115 (six : SixAt25) (seven : SevenAt29) : ManyGap 115 24 149311607502340185151291 :=
  advance (k:=21) (by decide) (bound24x114 six seven) (bound23x114 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x116 (six : SixAt25) (seven : SevenAt29) : ManyGap 116 24 173346817612659504389282 :=
  advance (k:=21) (by decide) (bound24x115 six seven) (bound23x115 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x117 (six : SixAt25) (seven : SevenAt29) : ManyGap 117 24 200560131592569370238051 :=
  advance (k:=21) (by decide) (bound24x116 six seven) (bound23x116 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x118 (six : SixAt25) (seven : SevenAt29) : ManyGap 118 24 231245374837497839559177 :=
  advance (k:=21) (by decide) (bound24x117 six seven) (bound23x117 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x119 (six : SixAt25) (seven : SevenAt29) : ManyGap 119 24 265699280887479723161585 :=
  advance (k:=21) (by decide) (bound24x118 six seven) (bound23x118 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x120 (six : SixAt25) (seven : SevenAt29) : ManyGap 120 24 304215712384219299666514 :=
  advance (k:=21) (by decide) (bound24x119 six seven) (bound23x119 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x121 (six : SixAt25) (seven : SevenAt29) : ManyGap 121 24 347078573477119285671500 :=
  advance (k:=21) (by decide) (bound24x120 six seven) (bound23x120 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x122 (six : SixAt25) (seven : SevenAt29) : ManyGap 122 24 394553138443940738527220 :=
  advance (k:=21) (by decide) (bound24x121 six seven) (bound23x121 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x123 (six : SixAt25) (seven : SevenAt29) : ManyGap 123 24 446875467716675487818337 :=
  advance (k:=21) (by decide) (bound24x122 six seven) (bound23x122 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x124 (six : SixAt25) (seven : SevenAt29) : ManyGap 124 24 504239519318516483745190 :=
  advance (k:=21) (by decide) (bound24x123 six seven) (bound23x123 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x125 (six : SixAt25) (seven : SevenAt29) : ManyGap 125 24 566781489343063913106503 :=
  advance (k:=21) (by decide) (bound24x124 six seven) (bound23x124 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x126 (six : SixAt25) (seven : SevenAt29) : ManyGap 126 24 634563849758429979703388 :=
  advance (k:=21) (by decide) (bound24x125 six seven) (bound23x125 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x127 (six : SixAt25) (seven : SevenAt29) : ManyGap 127 24 707558850665699356035648 :=
  advance (k:=21) (by decide) (bound24x126 six seven) (bound23x126 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x128 (six : SixAt25) (seven : SevenAt29) : ManyGap 128 24 785628578666029160492328 :=
  advance (k:=21) (by decide) (bound24x127 six seven) (bound23x127 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 24 868500902927081711014615 :=
  advance (k:=21) (by decide) (bound24x128 six seven) (bound23x128 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 24 955740520377892147557626 :=
  advance (k:=21) (by decide) (bound24x129 six seven) (bound23x129 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x131 (six : SixAt25) (seven : SevenAt29) : ManyGap 131 24 1046714171377136656869876 :=
  advance (k:=21) (by decide) (bound24x130 six seven) (bound23x130 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x132 (six : SixAt25) (seven : SevenAt29) : ManyGap 132 24 1140548934161866098462242 :=
  advance (k:=21) (by decide) (bound24x131 six seven) (bound23x131 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 24 1236165090961979395869264 :=
  advance (k:=21) (by decide) (bound24x132 six seven) (bound23x132 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 24 1332246660615020939289382 :=
  advance (k:=21) (by decide) (bound24x133 six seven) (bound23x133 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 24 1427192981784551738983266 :=
  advance (k:=21) (by decide) (bound24x134 six seven) (bound23x134 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 24 1519061031683714556896896 :=
  advance (k:=21) (by decide) (bound24x135 six seven) (bound23x135 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 24 1605496830536174064651892 :=
  advance (k:=21) (by decide) (bound24x136 six seven) (bound23x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 24 1683654009640895132371554 :=
  advance (k:=21) (by decide) (bound24x137 six seven) (bound23x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 24 1750292925731803693425937 :=
  advance (k:=21) (by decide) (bound24x138 six seven) (bound23x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 24 1802916479238500702375378 :=
  advance (k:=21) (by decide) (bound24x139 six seven) (bound23x139 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 24 1838518853135627002006827 :=
  advance (k:=21) (by decide) (bound24x140 six seven) (bound23x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 24 1853488382684918334987934 :=
  advance (k:=21) (by decide) (bound24x141 six seven) (bound23x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 24 1843493096080744758241019 :=
  advance (k:=21) (by decide) (bound24x142 six seven) (bound23x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 24 1803346046723653258427292 :=
  advance (k:=21) (by decide) (bound24x143 six seven) (bound23x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 24 1726847114009495050890718 :=
  improve (k:=21) (by decide) (by decide) (bound24x144 six seven) (bound23x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 24 1614564597737787483560318 :=
  improve (k:=21) (by decide) (by decide) (bound24x145 six seven) (bound23x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 24 1478394639669324041165763 :=
  improve (k:=21) (by decide) (by decide) (bound24x146 six seven) (range23 six seven 146 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 24 1313546463159169055600203 :=
  improve (k:=21) (by decide) (by decide) (bound24x147 six seven) (range23 six seven 147 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 24 1114325688142641328363496 :=
  improve (k:=21) (by decide) (by decide) (bound24x148 six seven) (range23 six seven 148 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 24 873974477006748198787623 :=
  improve (k:=21) (by decide) (by decide) (bound24x149 six seven) (range23 six seven 149 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 24 584485235457634630956184 :=
  improve (k:=21) (by decide) (by decide) (bound24x150 six seven) (range23 six seven 150 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 24 236383791078694468990559 :=
  improve (k:=21) (by decide) (by decide) (bound24x151 six seven) (range23 six seven 151 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound24x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 24 153 :=
  advance (k:=21) (by decide) (bound24x152 six seven) (range23 six seven 152 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range24 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 153, ManyGap n 24 153 :=
  many_up (k:=21) (by decide) (by decide) (bound24x153 six seven)
    (fun j hj => single23 six seven j (by omega))

theorem ready24 (six : SixAt25) (seven : SevenAt29) (hn : 150 ≤ n) :
    ∃ d, ManyGap n 24 d ∧ d ≤ (n-28).choose 22 := by
  by_cases e150 : n = 150
  · subst n
    exact ⟨_,(bound24x150 six seven),by decide +kernel⟩
  by_cases e151 : n = 151
  · subst n
    exact ⟨_,(bound24x151 six seven),by decide +kernel⟩
  by_cases e152 : n = 152
  · subst n
    exact ⟨_,(bound24x152 six seven),by decide +kernel⟩
  have hm : 153 ≤ n := by omega
  exact ⟨_,range24 six seven n hm,
    Nat.le_trans (by decide +kernel : 153 ≤ Nat.choose 125 22)
      (Nat.choose_le_choose 22 (Nat.sub_le_sub_right hm 28))⟩

theorem single24 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 150, Omit n 24 27 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready24 six seven hn
  exact ceiling_of_many (k:=23) (by omega) le_rfl h c

theorem restricted24 (six : SixAt25) (seven : SevenAt29)
    (hn : 150 ≤ n) : MixedResult n 24 := by
  obtain ⟨d,h,c⟩ := ready24 six seven hn
  exact mixed_of_many (k:=23) (by decide) (by omega) le_rfl h c

theorem loss24x145 (six : SixAt25) (seven : SevenAt29) : Margin 145 24 369237931695595833240242 :=
  margin_of_many (k:=23) (by decide) (bound24x145 six seven) (by decide +kernel) (by decide +kernel)

theorem loss24x146 (six : SixAt25) (seven : SevenAt29) : Margin 146 24 980145879939111367983592 :=
  margin_of_many (k:=23) (by decide) (bound24x146 six seven) (by decide +kernel) (by decide +kernel)

theorem loss24x147 (six : SixAt25) (seven : SevenAt29) : Margin 147 24 1727223786251090345121642 :=
  margin_of_many (k:=23) (by decide) (bound24x147 six seven) (by decide +kernel) (by decide +kernel)

theorem loss24x148 (six : SixAt25) (seven : SevenAt29) : Margin 148 24 2639149869073224307825397 :=
  margin_of_many (k:=23) (by decide) (bound24x148 six seven) (by decide +kernel) (by decide +kernel)

theorem loss24x149 (six : SixAt25) (seven : SevenAt29) : Margin 149 24 3750296726911885997766004 :=
  margin_of_many (k:=23) (by decide) (bound24x149 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary24 (six : SixAt25) (seven : SevenAt29)
    (hn : 145 ≤ n) : StarResult n 24 := by
  by_cases e145 : n = 145
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss24x145 six seven)
  by_cases e146 : n = 146
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss24x146 six seven)
  by_cases e147 : n = 147
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss24x147 six seven)
  by_cases e148 : n = 148
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss24x148 six seven)
  by_cases e149 : n = 149
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss24x149 six seven)
  have hm : 150 ≤ n := by omega
  exact stars_of_mixed (k:=23) (restricted24 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary24
#print axioms Erdos1020.Exterior.restricted24
