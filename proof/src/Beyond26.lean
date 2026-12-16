import Beyond25

/-! Explicit numerical deductions at rank 26. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound26x104 : ManyGap 104 26 378388830062184585951204 :=
  at_boundary (r:=26) (by decide) (by decide +kernel)

theorem bound26x105 (six : SixAt25) (seven : SevenAt29) : ManyGap 105 26 476600072640319997593810 :=
  advance (k:=23) (by decide) (bound26x104) (bound25x104 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x106 (six : SixAt25) (seven : SevenAt29) : ManyGap 106 26 597742452493465837321340 :=
  advance (k:=23) (by decide) (bound26x105 six seven) (bound25x105 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x107 (six : SixAt25) (seven : SevenAt29) : ManyGap 107 26 746568923237242217654948 :=
  advance (k:=23) (by decide) (bound26x106 six seven) (bound25x106 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x108 (six : SixAt25) (seven : SevenAt29) : ManyGap 108 26 928689466668141173073640 :=
  advance (k:=23) (by decide) (bound26x107 six seven) (bound25x107 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x109 (six : SixAt25) (seven : SevenAt29) : ManyGap 109 26 1150700421611916750619990 :=
  advance (k:=23) (by decide) (bound26x108 six seven) (bound25x108 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x110 (six : SixAt25) (seven : SevenAt29) : ManyGap 110 26 1420328576500636521894570 :=
  advance (k:=23) (by decide) (bound26x109 six seven) (bound25x109 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x111 (six : SixAt25) (seven : SevenAt29) : ManyGap 111 26 1746590792435857994368473 :=
  advance (k:=23) (by decide) (bound26x110 six seven) (bound25x110 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x112 (six : SixAt25) (seven : SevenAt29) : ManyGap 112 26 2139969753324428016978127 :=
  advance (k:=23) (by decide) (bound26x111 six seven) (bound25x111 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x113 (six : SixAt25) (seven : SevenAt29) : ManyGap 113 26 2612606203839108026775556 :=
  advance (k:=23) (by decide) (bound26x112 six seven) (bound25x112 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x114 (six : SixAt25) (seven : SevenAt29) : ManyGap 114 26 3178507719739078682133977 :=
  advance (k:=23) (by decide) (bound26x113 six seven) (bound25x113 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x115 (six : SixAt25) (seven : SevenAt29) : ManyGap 115 26 3853773654759282948540054 :=
  advance (k:=23) (by decide) (bound26x114 six seven) (bound25x114 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x116 (six : SixAt25) (seven : SevenAt29) : ManyGap 116 26 4656835414026909014935397 :=
  advance (k:=23) (by decide) (bound26x115 six seven) (bound25x115 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x117 (six : SixAt25) (seven : SevenAt29) : ManyGap 117 26 5608710595412413742637596 :=
  advance (k:=23) (by decide) (bound26x116 six seven) (bound25x116 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x118 (six : SixAt25) (seven : SevenAt29) : ManyGap 118 26 6733268792925999621254767 :=
  advance (k:=23) (by decide) (bound26x117 six seven) (bound25x117 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x119 (six : SixAt25) (seven : SevenAt29) : ManyGap 119 26 8057505940968686214372644 :=
  advance (k:=23) (by decide) (bound26x118 six seven) (bound25x118 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x120 (six : SixAt25) (seven : SevenAt29) : ManyGap 120 26 9611822959997196783582558 :=
  advance (k:=23) (by decide) (bound26x119 six seven) (bound25x119 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x121 (six : SixAt25) (seven : SevenAt29) : ManyGap 121 26 11430303143264213521388787 :=
  advance (k:=23) (by decide) (bound26x120 six seven) (bound25x120 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x122 (six : SixAt25) (seven : SevenAt29) : ManyGap 122 26 13550981437497186606536110 :=
  advance (k:=23) (by decide) (bound26x121 six seven) (bound25x121 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x123 (six : SixAt25) (seven : SevenAt29) : ManyGap 123 26 16016097206941957757673163 :=
  advance (k:=23) (by decide) (bound26x122 six seven) (bound25x122 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x124 (six : SixAt25) (seven : SevenAt29) : ManyGap 124 26 18872320175081903283562146 :=
  advance (k:=23) (by decide) (bound26x123 six seven) (bound25x123 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x125 (six : SixAt25) (seven : SevenAt29) : ManyGap 125 26 22170936946417816720446911 :=
  advance (k:=23) (by decide) (bound26x124 six seven) (bound25x124 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x126 (six : SixAt25) (seven : SevenAt29) : ManyGap 126 26 25967982745039320690623276 :=
  advance (k:=23) (by decide) (bound26x125 six seven) (bound25x125 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x127 (six : SixAt25) (seven : SevenAt29) : ManyGap 127 26 30324299676671980401063967 :=
  advance (k:=23) (by decide) (bound26x126 six seven) (bound25x126 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x128 (six : SixAt25) (seven : SevenAt29) : ManyGap 128 26 35305501841819136903434174 :=
  advance (k:=23) (by decide) (bound26x127 six seven) (bound25x127 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 26 40981826275610562851539605 :=
  advance (k:=23) (by decide) (bound26x128 six seven) (bound25x128 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 26 47427844262704231853845636 :=
  advance (k:=23) (by decide) (bound26x129 six seven) (bound25x129 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x131 (six : SixAt25) (seven : SevenAt29) : ManyGap 131 26 54722002281417763905997458 :=
  advance (k:=23) (by decide) (bound26x130 six seven) (bound25x130 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x132 (six : SixAt25) (seven : SevenAt29) : ManyGap 132 26 62945955512942714513174566 :=
  advance (k:=23) (by decide) (bound26x131 six seven) (bound25x131 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 26 72183649325458306447488360 :=
  advance (k:=23) (by decide) (bound26x132 six seven) (bound25x132 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 26 82520095195302137756210816 :=
  advance (k:=23) (by decide) (bound26x133 six seven) (bound25x133 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 26 94039859683230441445329126 :=
  advance (k:=23) (by decide) (bound26x134 six seven) (bound25x134 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 26 106825219875868761873709338 :=
  advance (k:=23) (by decide) (bound26x135 six seven) (bound25x135 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 26 120953916339321585202813196 :=
  advance (k:=23) (by decide) (bound26x136 six seven) (bound25x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 26 136496421320627155026917430 :=
  advance (k:=23) (by decide) (bound26x137 six seven) (bound25x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 26 153512624229860838050738616 :=
  advance (k:=23) (by decide) (bound26x138 six seven) (bound25x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 26 172047817942813820485738776 :=
  advance (k:=23) (by decide) (bound26x139 six seven) (bound25x139 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 26 192128043340344305223516283 :=
  advance (k:=23) (by decide) (bound26x140 six seven) (bound25x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 26 213755878352246917457730388 :=
  advance (k:=23) (by decide) (bound26x141 six seven) (bound25x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 26 236905361465692899161247790 :=
  advance (k:=23) (by decide) (bound26x142 six seven) (bound25x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 26 261515882960921445788179766 :=
  advance (k:=23) (by decide) (bound26x143 six seven) (bound25x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 26 287484847122408717173591441 :=
  advance (k:=23) (by decide) (bound26x144 six seven) (bound25x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 26 314658873627530120262830648 :=
  advance (k:=23) (by decide) (bound26x145 six seven) (bound25x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 26 342823265454150530383794213 :=
  advance (k:=23) (by decide) (bound26x146 six seven) (bound25x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 26 371697390233824355581518186 :=
  advance (k:=23) (by decide) (bound26x147 six seven) (bound25x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 26 400940376272952181318251477 :=
  advance (k:=23) (by decide) (bound26x148 six seven) (bound25x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 26 430138922920683681598703281 :=
  advance (k:=23) (by decide) (bound26x149 six seven) (bound25x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 26 458792791267423710267676486 :=
  advance (k:=23) (by decide) (bound26x150 six seven) (bound25x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 26 486297561150509691482792662 :=
  advance (k:=23) (by decide) (bound26x151 six seven) (bound25x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 26 511924171342240090819407500 :=
  advance (k:=23) (by decide) (bound26x152 six seven) (bound25x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 26 534794679945550961418147773 :=
  advance (k:=23) (by decide) (bound26x153 six seven) (bound25x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 26 554035112483435555080225721 :=
  advance (k:=23) (by decide) (bound26x154 six seven) (bound25x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 26 568879461109058941412095448 :=
  advance (k:=23) (by decide) (bound26x155 six seven) (bound25x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 26 578408904211541854219666403 :=
  advance (k:=23) (by decide) (bound26x156 six seven) (bound25x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 26 581523048543269819353488461 :=
  advance (k:=23) (by decide) (bound26x157 six seven) (bound25x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 26 576906078420721312578916697 :=
  advance (k:=23) (by decide) (bound26x158 six seven) (bound25x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 26 562986965497904172146285886 :=
  advance (k:=23) (by decide) (bound26x159 six seven) (bound25x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 26 537892760958314305617337628 :=
  improve (k:=23) (by decide) (by decide) (bound26x160 six seven) (bound25x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 26 502714305956830613316077789 :=
  improve (k:=23) (by decide) (by decide) (bound26x161 six seven) (bound25x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 26 460227810626006437839975550 :=
  improve (k:=23) (by decide) (by decide) (bound26x162 six seven) (range25 six seven 162 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 26 408994239997516046980857311 :=
  improve (k:=23) (by decide) (by decide) (bound26x163 six seven) (range25 six seven 163 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 26 347306503569718130962360272 :=
  improve (k:=23) (by decide) (by decide) (bound26x164 six seven) (range25 six seven 164 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 26 273142323978439859015623433 :=
  improve (k:=23) (by decide) (by decide) (bound26x165 six seven) (range25 six seven 165 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 26 184109302467559620818503594 :=
  improve (k:=23) (by decide) (by decide) (bound26x166 six seven) (range25 six seven 166 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 26 77380967931391935279706155 :=
  improve (k:=23) (by decide) (by decide) (bound26x167 six seven) (range25 six seven 167 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound26x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 26 169 :=
  advance (k:=23) (by decide) (bound26x168 six seven) (range25 six seven 168 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range26 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 169, ManyGap n 26 169 :=
  many_up (k:=23) (by decide) (by decide) (bound26x169 six seven)
    (fun j hj => single25 six seven j (by omega))

theorem ready26 (six : SixAt25) (seven : SevenAt29) (hn : 166 ≤ n) :
    ∃ d, ManyGap n 26 d ∧ d ≤ (n-30).choose 24 := by
  by_cases e166 : n = 166
  · subst n
    exact ⟨_,(bound26x166 six seven),by decide +kernel⟩
  by_cases e167 : n = 167
  · subst n
    exact ⟨_,(bound26x167 six seven),by decide +kernel⟩
  by_cases e168 : n = 168
  · subst n
    exact ⟨_,(bound26x168 six seven),by decide +kernel⟩
  have hm : 169 ≤ n := by omega
  exact ⟨_,range26 six seven n hm,
    Nat.le_trans (by decide +kernel : 169 ≤ Nat.choose 139 24)
      (Nat.choose_le_choose 24 (Nat.sub_le_sub_right hm 30))⟩

theorem single26 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 166, Omit n 26 29 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready26 six seven hn
  exact ceiling_of_many (k:=25) (by omega) le_rfl h c

theorem restricted26 (six : SixAt25) (seven : SevenAt29)
    (hn : 166 ≤ n) : MixedResult n 26 := by
  obtain ⟨d,h,c⟩ := ready26 six seven hn
  exact mixed_of_many (k:=25) (by decide) (by omega) le_rfl h c

theorem loss26x160 (six : SixAt25) (seven : SevenAt29) : Margin 160 26 4402341803701581950411394 :=
  margin_of_many (k:=25) (by decide) (bound26x160 six seven) (by decide +kernel) (by decide +kernel)

theorem loss26x161 (six : SixAt25) (seven : SevenAt29) : Margin 161 26 161214349230526189500489652 :=
  margin_of_many (k:=25) (by decide) (bound26x161 six seven) (by decide +kernel) (by decide +kernel)

theorem loss26x162 (six : SixAt25) (seven : SevenAt29) : Margin 162 26 357192387254920823707831491 :=
  margin_of_many (k:=25) (by decide) (bound26x162 six seven) (by decide +kernel) (by decide +kernel)

theorem loss26x163 (six : SixAt25) (seven : SevenAt29) : Margin 163 26 595656920610139633391275730 :=
  margin_of_many (k:=25) (by decide) (bound26x163 six seven) (by decide +kernel) (by decide +kernel)

theorem loss26x164 (six : SixAt25) (seven : SevenAt29) : Margin 164 26 885355024593848833933838369 :=
  margin_of_many (k:=25) (by decide) (bound26x164 six seven) (by decide +kernel) (by decide +kernel)

theorem loss26x165 (six : SixAt25) (seven : SevenAt29) : Margin 165 26 1236740865005355950494898208 :=
  margin_of_many (k:=25) (by decide) (bound26x165 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary26 (six : SixAt25) (seven : SevenAt29)
    (hn : 160 ≤ n) : StarResult n 26 := by
  by_cases e160 : n = 160
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss26x160 six seven)
  by_cases e161 : n = 161
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss26x161 six seven)
  by_cases e162 : n = 162
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss26x162 six seven)
  by_cases e163 : n = 163
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss26x163 six seven)
  by_cases e164 : n = 164
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss26x164 six seven)
  by_cases e165 : n = 165
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss26x165 six seven)
  have hm : 166 ≤ n := by omega
  exact stars_of_mixed (k:=25) (restricted26 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary26
#print axioms Erdos1020.Exterior.restricted26
