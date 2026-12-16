import Beyond26

/-! Explicit numerical deductions at rank 27. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound27x108 : ManyGap 108 27 3524126341869262593154334 :=
  at_boundary (r:=27) (by decide) (by decide +kernel)

theorem bound27x109 (six : SixAt25) (seven : SevenAt29) : ManyGap 109 27 4452712415207742554553274 :=
  advance (k:=24) (by decide) (bound27x108) (bound26x108 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x110 (six : SixAt25) (seven : SevenAt29) : ManyGap 110 27 5603264768725096350700084 :=
  advance (k:=24) (by decide) (bound27x109 six seven) (bound26x109 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x111 (six : SixAt25) (seven : SevenAt29) : ManyGap 111 27 7023382435471064142713994 :=
  advance (k:=24) (by decide) (bound27x110 six seven) (bound26x110 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x112 (six : SixAt25) (seven : SevenAt29) : ManyGap 112 27 8769674367930670900409467 :=
  advance (k:=24) (by decide) (bound27x111 six seven) (bound26x111 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x113 (six : SixAt25) (seven : SevenAt29) : ManyGap 113 27 10909222772855083627063394 :=
  advance (k:=24) (by decide) (bound27x112 six seven) (bound26x112 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x114 (six : SixAt25) (seven : SevenAt29) : ManyGap 114 27 13521237849277860640518750 :=
  advance (k:=24) (by decide) (bound27x113 six seven) (bound26x113 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x115 (six : SixAt25) (seven : SevenAt29) : ManyGap 115 27 16698920200456193029287887 :=
  advance (k:=24) (by decide) (bound27x114 six seven) (bound26x114 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x116 (six : SixAt25) (seven : SevenAt29) : ManyGap 116 27 20551546758290431493606861 :=
  advance (k:=24) (by decide) (bound27x115 six seven) (bound26x115 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x117 (six : SixAt25) (seven : SevenAt29) : ManyGap 117 27 25206795111611633801311258 :=
  advance (k:=24) (by decide) (bound27x116 six seven) (bound26x116 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x118 (six : SixAt25) (seven : SevenAt29) : ManyGap 118 27 30813319548077918218230654 :=
  advance (k:=24) (by decide) (bound27x117 six seven) (bound26x117 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x119 (six : SixAt25) (seven : SevenAt29) : ManyGap 119 27 37543589758125105318398971 :=
  advance (k:=24) (by decide) (bound27x118 six seven) (bound26x118 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x120 (six : SixAt25) (seven : SevenAt29) : ManyGap 120 27 45596999832590094869353530 :=
  advance (k:=24) (by decide) (bound27x119 six seven) (bound26x119 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x121 (six : SixAt25) (seven : SevenAt29) : ManyGap 121 27 55203250700666333440675443 :=
  advance (k:=24) (by decide) (bound27x120 six seven) (bound26x120 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x122 (six : SixAt25) (seven : SevenAt29) : ManyGap 122 27 66626003287321235951734605 :=
  advance (k:=24) (by decide) (bound27x121 six seven) (bound26x121 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x123 (six : SixAt25) (seven : SevenAt29) : ManyGap 123 27 80166792438940176135631390 :=
  advance (k:=24) (by decide) (bound27x122 six seven) (bound26x122 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x124 (six : SixAt25) (seven : SevenAt29) : ManyGap 124 27 96169182778666561118030978 :=
  advance (k:=24) (by decide) (bound27x123 six seven) (bound26x123 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x125 (six : SixAt25) (seven : SevenAt29) : ManyGap 125 27 115023136755845693261684429 :=
  advance (k:=24) (by decide) (bound27x124 six seven) (bound26x124 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x126 (six : SixAt25) (seven : SevenAt29) : ManyGap 126 27 137169551824758091269906625 :=
  advance (k:=24) (by decide) (bound27x125 six seven) (bound26x125 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x127 (six : SixAt25) (seven : SevenAt29) : ManyGap 127 27 163104907421856028519894776 :=
  advance (k:=24) (by decide) (bound27x126 six seven) (bound26x126 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x128 (six : SixAt25) (seven : SevenAt29) : ManyGap 128 27 193385942606463270331185043 :=
  advance (k:=24) (by decide) (bound27x127 six seven) (bound26x127 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 27 228634264193748777965981517 :=
  advance (k:=24) (by decide) (bound27x128 six seven) (bound26x128 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 27 269540762514370448226902670 :=
  advance (k:=24) (by decide) (bound27x129 six seven) (bound26x129 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x131 (six : SixAt25) (seven : SevenAt29) : ManyGap 131 27 316869684443372963623491982 :=
  advance (k:=24) (by decide) (bound27x130 six seven) (bound26x130 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x132 (six : SixAt25) (seven : SevenAt29) : ManyGap 132 27 371462180108612317839951940 :=
  advance (k:=24) (by decide) (bound27x131 six seven) (bound26x131 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 27 434239099601300012690659406 :=
  advance (k:=24) (by decide) (bound27x132 six seven) (bound26x132 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 27 506202767752719387582230666 :=
  advance (k:=24) (by decide) (bound27x133 six seven) (bound26x133 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 27 588437407062339510217062442 :=
  advance (k:=24) (by decide) (bound27x134 six seven) (bound26x134 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 27 682107892115717529317829338 :=
  advance (k:=24) (by decide) (bound27x135 six seven) (bound26x135 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 27 788456465773257158557460926 :=
  advance (k:=24) (by decide) (bound27x136 six seven) (bound26x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 27 908796970677201696887539772 :=
  advance (k:=24) (by decide) (bound27x137 six seven) (bound26x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 27 1044506058018070090552179852 :=
  advance (k:=24) (by decide) (bound27x138 six seven) (bound26x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 27 1197010726340154204163724898 :=
  advance (k:=24) (by decide) (bound27x139 six seven) (bound26x139 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 27 1367771413316978617658830584 :=
  advance (k:=24) (by decide) (bound27x140 six seven) (bound26x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 27 1558259904860707491949862617 :=
  advance (k:=24) (by decide) (bound27x141 six seven) (bound26x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 27 1769932393152204700202476655 :=
  advance (k:=24) (by decide) (bound27x142 six seven) (bound26x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 27 2004196682485367564826108345 :=
  advance (k:=24) (by decide) (bound27x143 six seven) (bound26x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 27 2262372348184758324598101131 :=
  advance (k:=24) (by decide) (bound27x144 six seven) (bound26x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 27 2545642425222263772890302312 :=
  advance (k:=24) (by decide) (bound27x145 six seven) (bound26x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 27 2854994933634987619381598460 :=
  advance (k:=24) (by decide) (bound27x146 six seven) (bound26x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 27 3191152230621137273128893573 :=
  advance (k:=24) (by decide) (bound27x147 six seven) (bound26x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 27 3554493773553968225629168659 :=
  advance (k:=24) (by decide) (bound27x148 six seven) (bound26x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 27 3944982217480221912982046076 :=
  advance (k:=24) (by decide) (bound27x149 six seven) (bound26x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 27 4362074497576530201763831387 :=
  advance (k:=24) (by decide) (bound27x150 six seven) (bound26x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 27 4804615027593658104828302498 :=
  advance (k:=24) (by decide) (bound27x151 six seven) (bound26x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 27 5270707631161639595744464185 :=
  advance (k:=24) (by decide) (bound27x152 six seven) (bound26x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 27 5757562222506296958671111210 :=
  advance (k:=24) (by decide) (bound27x153 six seven) (bound26x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 27 6261311553181372003180428256 :=
  advance (k:=24) (by decide) (bound27x154 six seven) (bound26x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 27 6776974049052463897516236228 :=
  advance (k:=24) (by decide) (bound27x155 six seven) (bound26x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 27 7298512638896787765960978551 :=
  advance (k:=24) (by decide) (bound27x156 six seven) (bound26x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 27 7818623328436300526441042329 :=
  advance (k:=24) (by decide) (bound27x157 six seven) (bound26x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 27 8328483823742888632501784415 :=
  advance (k:=24) (by decide) (bound27x158 six seven) (bound26x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 27 8817455099996493737491406312 :=
  advance (k:=24) (by decide) (bound27x159 six seven) (bound26x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 27 9272727625991874134821504598 :=
  advance (k:=24) (by decide) (bound27x160 six seven) (bound26x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 27 9678902584062953699417712226 :=
  advance (k:=24) (by decide) (bound27x161 six seven) (bound26x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 27 10020817306996873370827708015 :=
  advance (k:=24) (by decide) (bound27x162 six seven) (bound26x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 27 10285067079598485174460341565 :=
  advance (k:=24) (by decide) (bound27x163 six seven) (bound26x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 27 10455596786240782411757754476 :=
  advance (k:=24) (by decide) (bound27x164 six seven) (bound26x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 27 10513205185826791342177551948 :=
  advance (k:=24) (by decide) (bound27x165 six seven) (bound26x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 27 10434961669393724084632115381 :=
  advance (k:=24) (by decide) (bound27x166 six seven) (bound26x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 27 10193520951858498316942821975 :=
  advance (k:=24) (by decide) (bound27x167 six seven) (bound26x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 27 9756318878276224625517611130 :=
  improve (k:=24) (by decide) (by decide) (bound27x168 six seven) (bound26x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 27 9135007502226391313273896699 :=
  improve (k:=24) (by decide) (by decide) (bound27x169 six seven) (bound26x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 27 8385937577938682397158616668 :=
  improve (k:=24) (by decide) (by decide) (bound27x170 six seven) (range26 six seven 170 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 27 7484149207548538767689001837 :=
  improve (k:=24) (by decide) (by decide) (bound27x171 six seven) (range26 six seven 171 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 27 6400057856888461634080075006 :=
  improve (k:=24) (by decide) (by decide) (bound27x172 six seven) (range26 six seven 172 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 27 5098643343901063175722168175 :=
  improve (k:=24) (by decide) (by decide) (bound27x173 six seven) (range26 six seven 173 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 27 3538504508571259754385324144 :=
  improve (k:=24) (by decide) (by decide) (bound27x174 six seven) (range26 six seven 174 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 27 1670758606535343970163883913 :=
  improve (k:=24) (by decide) (by decide) (bound27x175 six seven) (range26 six seven 175 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 27 13506851 :=
  improve (k:=24) (by decide) (by decide) (bound27x176 six seven) (range26 six seven 176 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound27x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 27 178 :=
  advance (k:=24) (by decide) (bound27x177 six seven) (range26 six seven 177 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range27 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 178, ManyGap n 27 178 :=
  many_up (k:=24) (by decide) (by decide) (bound27x178 six seven)
    (fun j hj => single26 six seven j (by omega))

theorem ready27 (six : SixAt25) (seven : SevenAt29) (hn : 174 ≤ n) :
    ∃ d, ManyGap n 27 d ∧ d ≤ (n-31).choose 25 := by
  by_cases e174 : n = 174
  · subst n
    exact ⟨_,(bound27x174 six seven),by decide +kernel⟩
  by_cases e175 : n = 175
  · subst n
    exact ⟨_,(bound27x175 six seven),by decide +kernel⟩
  by_cases e176 : n = 176
  · subst n
    exact ⟨_,(bound27x176 six seven),by decide +kernel⟩
  by_cases e177 : n = 177
  · subst n
    exact ⟨_,(bound27x177 six seven),by decide +kernel⟩
  have hm : 178 ≤ n := by omega
  exact ⟨_,range27 six seven n hm,
    Nat.le_trans (by decide +kernel : 178 ≤ Nat.choose 147 25)
      (Nat.choose_le_choose 25 (Nat.sub_le_sub_right hm 31))⟩

theorem single27 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 174, Omit n 27 30 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready27 six seven hn
  exact ceiling_of_many (k:=26) (by omega) le_rfl h c

theorem restricted27 (six : SixAt25) (seven : SevenAt29)
    (hn : 174 ≤ n) : MixedResult n 27 := by
  obtain ⟨d,h,c⟩ := ready27 six seven hn
  exact mixed_of_many (k:=26) (by decide) (by omega) le_rfl h c

theorem loss27x168 (six : SixAt25) (seven : SevenAt29) : Margin 168 27 130627514312087237918426745 :=
  margin_of_many (k:=26) (by decide) (bound27x168 six seven) (by decide +kernel) (by decide +kernel)

theorem loss27x169 (six : SixAt25) (seven : SevenAt29) : Margin 169 27 2928812816883727515869753070 :=
  margin_of_many (k:=26) (by decide) (bound27x169 six seven) (by decide +kernel) (by decide +kernel)

theorem loss27x170 (six : SixAt25) (seven : SevenAt29) : Margin 170 27 6425690463436593041344499981 :=
  margin_of_many (k:=26) (by decide) (bound27x170 six seven) (by decide +kernel) (by decide +kernel)

theorem loss27x171 (six : SixAt25) (seven : SevenAt29) : Margin 171 27 10671638034277167482934527092 :=
  margin_of_many (k:=26) (by decide) (bound27x171 six seven) (by decide +kernel) (by decide +kernel)

theorem loss27x172 (six : SixAt25) (seven : SevenAt29) : Margin 172 27 15819373975507885553994169203 :=
  margin_of_many (k:=26) (by decide) (bound27x172 six seven) (by decide +kernel) (by decide +kernel)

theorem loss27x173 (six : SixAt25) (seven : SevenAt29) : Margin 173 27 22051201267398680758662738314 :=
  margin_of_many (k:=26) (by decide) (bound27x173 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary27 (six : SixAt25) (seven : SevenAt29)
    (hn : 168 ≤ n) : StarResult n 27 := by
  by_cases e168 : n = 168
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss27x168 six seven)
  by_cases e169 : n = 169
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss27x169 six seven)
  by_cases e170 : n = 170
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss27x170 six seven)
  by_cases e171 : n = 171
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss27x171 six seven)
  by_cases e172 : n = 172
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss27x172 six seven)
  by_cases e173 : n = 173
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss27x173 six seven)
  have hm : 174 ≤ n := by omega
  exact stars_of_mixed (k:=26) (restricted27 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary27
#print axioms Erdos1020.Exterior.restricted27
