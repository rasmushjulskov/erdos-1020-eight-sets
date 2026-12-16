import Beyond28

/-! Explicit numerical deductions at rank 29. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound29x116 : ManyGap 116 29 306247928836854218347226256 :=
  at_boundary (r:=29) (by decide) (by decide +kernel)

theorem bound29x117 (six : SixAt25) (seven : SevenAt29) : ManyGap 117 29 388979823779060914563350258 :=
  advance (k:=26) (by decide) (bound29x116) (bound28x116 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x118 (six : SixAt25) (seven : SevenAt29) : ManyGap 118 29 492258441658858569491859945 :=
  advance (k:=26) (by decide) (bound29x117 six seven) (bound28x117 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x119 (six : SixAt25) (seven : SevenAt29) : ManyGap 119 29 620737058364082594662873794 :=
  advance (k:=26) (by decide) (bound29x118 six seven) (bound28x118 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x120 (six : SixAt25) (seven : SevenAt29) : ManyGap 120 29 780019464173568523301859121 :=
  advance (k:=26) (by decide) (bound29x119 six seven) (bound28x119 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x121 (six : SixAt25) (seven : SevenAt29) : ManyGap 121 29 976832156077711706476035043 :=
  advance (k:=26) (by decide) (bound29x120 six seven) (bound28x120 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x122 (six : SixAt25) (seven : SevenAt29) : ManyGap 122 29 1219223359409152191889551469 :=
  advance (k:=26) (by decide) (bound29x121 six seven) (bound28x121 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x123 (six : SixAt25) (seven : SevenAt29) : ManyGap 123 29 1516792230586583708929225777 :=
  advance (k:=26) (by decide) (bound29x122 six seven) (bound28x122 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x124 (six : SixAt25) (seven : SevenAt29) : ManyGap 124 29 1880951854238236505230438399 :=
  advance (k:=26) (by decide) (bound29x123 six seven) (bound28x123 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x125 (six : SixAt25) (seven : SevenAt29) : ManyGap 125 29 2325229896867199251754495850 :=
  advance (k:=26) (by decide) (bound29x124 six seven) (bound28x124 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x126 (six : SixAt25) (seven : SevenAt29) : ManyGap 126 29 2865611005970710776050828768 :=
  advance (k:=26) (by decide) (bound29x125 six seven) (bound28x125 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x127 (six : SixAt25) (seven : SevenAt29) : ManyGap 127 29 3520925236372856391065177704 :=
  advance (k:=26) (by decide) (bound29x126 six seven) (bound28x126 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x128 (six : SixAt25) (seven : SevenAt29) : ManyGap 128 29 4313286930077430150890582584 :=
  advance (k:=26) (by decide) (bound29x127 six seven) (bound28x127 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 29 5268588554606121802924898149 :=
  advance (k:=26) (by decide) (bound29x128 six seven) (bound28x128 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 29 6417053996118091786826554826 :=
  advance (k:=26) (by decide) (bound29x129 six seven) (bound28x129 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x131 (six : SixAt25) (seven : SevenAt29) : ManyGap 131 29 7793855684560619488199940264 :=
  advance (k:=26) (by decide) (bound29x130 six seven) (bound28x130 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x132 (six : SixAt25) (seven : SevenAt29) : ManyGap 132 29 9439799673507728209447564216 :=
  advance (k:=26) (by decide) (bound29x131 six seven) (bound28x131 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 29 11402082376678897944106759842 :=
  advance (k:=26) (by decide) (bound29x132 six seven) (bound28x132 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 29 13735122039450677437346112324 :=
  advance (k:=26) (by decide) (bound29x133 six seven) (bound28x133 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 29 16501467152365874257869535304 :=
  advance (k:=26) (by decide) (bound29x134 six seven) (bound28x134 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 29 19772782840939474351216595442 :=
  advance (k:=26) (by decide) (bound29x135 six seven) (bound28x135 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 29 23630914727286803888803740314 :=
  advance (k:=26) (by decide) (bound29x136 six seven) (bound28x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 29 28169027859401519943054440676 :=
  advance (k:=26) (by decide) (bound29x137 six seven) (bound28x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 29 33492815980425627705742386846 :=
  advance (k:=26) (by decide) (bound29x138 six seven) (bound28x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 29 39721773574414890160219017690 :=
  advance (k:=26) (by decide) (bound29x139 six seven) (bound28x139 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 29 46990519671056469520642161188 :=
  advance (k:=26) (by decide) (bound29x140 six seven) (bound28x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 29 55450158193257314092388350686 :=
  advance (k:=26) (by decide) (bound29x141 six seven) (bound28x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 29 65269654538106712803151220950 :=
  advance (k:=26) (by decide) (bound29x142 six seven) (bound28x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 29 76637202110274628395791977353 :=
  advance (k:=26) (by decide) (bound29x143 six seven) (bound28x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 29 89761546715289953240640116593 :=
  advance (k:=26) (by decide) (bound29x144 six seven) (bound28x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 29 104873229700628485062181669760 :=
  advance (k:=26) (by decide) (bound29x145 six seven) (bound28x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 29 122225702269796334876445897190 :=
  advance (k:=26) (by decide) (bound29x146 six seven) (bound28x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 29 142096253210436947411171196984 :=
  advance (k:=26) (by decide) (bound29x147 six seven) (bound28x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 29 164786680043616612557951288050 :=
  advance (k:=26) (by decide) (bound29x148 six seven) (bound28x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 29 190623618931021770427880540741 :=
  advance (k:=26) (by decide) (bound29x149 six seven) (bound28x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 29 219958439081902444823051196543 :=
  advance (k:=26) (by decide) (bound29x150 six seven) (bound28x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 29 253166607124415895151098390673 :=
  advance (k:=26) (by decide) (bound29x151 six seven) (bound28x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 29 290646407559010737803757291282 :=
  advance (k:=26) (by decide) (bound29x152 six seven) (bound28x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 29 332816882340533026797310077451 :=
  advance (k:=26) (by decide) (bound29x153 six seven) (bound28x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 29 380114825168476072422652787522 :=
  advance (k:=26) (by decide) (bound29x154 six seven) (bound28x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 29 432990633415351708034942232170 :=
  advance (k:=26) (by decide) (bound29x155 six seven) (bound28x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 29 491902781874254897750228336991 :=
  advance (k:=26) (by decide) (bound29x156 six seven) (bound28x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 29 557310818111788674818045318755 :=
  advance (k:=26) (by decide) (bound29x157 six seven) (bound28x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 29 629666862751914543529184671309 :=
  advance (k:=26) (by decide) (bound29x158 six seven) (bound28x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 29 709405312996294937910414687557 :=
  advance (k:=26) (by decide) (bound29x159 six seven) (bound28x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 29 796930390254299681901089153835 :=
  advance (k:=26) (by decide) (bound29x160 six seven) (bound28x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 29 892601105034273669799165343040 :=
  advance (k:=26) (by decide) (bound29x161 six seven) (bound28x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 29 996713132506808484081091312283 :=
  advance (k:=26) (by decide) (bound29x162 six seven) (bound28x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 29 1109476998388305564329057786792 :=
  advance (k:=26) (by decide) (bound29x163 six seven) (bound28x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 29 1230995185159309071698637444756 :=
  advance (k:=26) (by decide) (bound29x164 six seven) (bound28x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 29 1361239425206510472310535707725 :=
  advance (k:=26) (by decide) (bound29x165 six seven) (bound28x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 29 1500023470615504757825936564610 :=
  advance (k:=26) (by decide) (bound29x166 six seven) (bound28x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 29 1646970487214498323731369026483 :=
  advance (k:=26) (by decide) (bound29x167 six seven) (bound28x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 29 1801474068849719174759061649577 :=
  advance (k:=26) (by decide) (bound29x168 six seven) (bound28x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 29 1962651690859236868824221517686 :=
  advance (k:=26) (by decide) (bound29x169 six seven) (bound28x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 29 2129289215309054839730354562965 :=
  advance (k:=26) (by decide) (bound29x170 six seven) (bound28x170 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 29 2299825197761606803150004356983 :=
  advance (k:=26) (by decide) (bound29x171 six seven) (bound28x171 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 29 2472374673875041551228106988109 :=
  advance (k:=26) (by decide) (bound29x172 six seven) (bound28x172 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 29 2644665473978631398106833846712 :=
  advance (k:=26) (by decide) (bound29x173 six seven) (bound28x173 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 29 2813962648427038414106991110761 :=
  advance (k:=26) (by decide) (bound29x174 six seven) (bound28x174 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 29 2976978902986224980007142331425 :=
  advance (k:=26) (by decide) (bound29x175 six seven) (bound28x175 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 29 3129768592957213816793983830673 :=
  advance (k:=26) (by decide) (bound29x176 six seven) (bound28x176 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 29 3267602419089651806803599417074 :=
  advance (k:=26) (by decide) (bound29x177 six seven) (bound28x177 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x179 (six : SixAt25) (seven : SevenAt29) : ManyGap 179 29 3385381738039637886860280428966 :=
  advance (k:=26) (by decide) (bound29x178 six seven) (bound28x178 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x180 (six : SixAt25) (seven : SevenAt29) : ManyGap 180 29 3479005806694679970645256149276 :=
  advance (k:=26) (by decide) (bound29x179 six seven) (bound28x179 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x181 (six : SixAt25) (seven : SevenAt29) : ManyGap 181 29 3543575486842110086879599606004 :=
  advance (k:=26) (by decide) (bound29x180 six seven) (bound28x180 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x182 (six : SixAt25) (seven : SevenAt29) : ManyGap 182 29 3573245486890208645249914355150 :=
  advance (k:=26) (by decide) (bound29x181 six seven) (bound28x181 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x183 (six : SixAt25) (seven : SevenAt29) : ManyGap 183 29 3561050657566037277390692353962 :=
  advance (k:=26) (by decide) (bound29x182 six seven) (bound28x182 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x184 (six : SixAt25) (seven : SevenAt29) : ManyGap 184 29 3498702027350739164213746628264 :=
  advance (k:=26) (by decide) (bound29x183 six seven) (bound28x183 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x185 (six : SixAt25) (seven : SevenAt29) : ManyGap 185 29 3376347585625833544309793694632 :=
  improve (k:=26) (by decide) (by decide) (bound29x184 six seven) (bound28x184 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x186 (six : SixAt25) (seven : SevenAt29) : ManyGap 186 29 3183151720832836102589247668129 :=
  improve (k:=26) (by decide) (by decide) (bound29x185 six seven) (bound28x185 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x187 (six : SixAt25) (seven : SevenAt29) : ManyGap 187 29 2950932180138040818677573350985 :=
  improve (k:=26) (by decide) (by decide) (bound29x186 six seven) (bound28x186 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x188 (six : SixAt25) (seven : SevenAt29) : ManyGap 188 29 2672168722888827909816504879110 :=
  improve (k:=26) (by decide) (by decide) (bound29x187 six seven) (range28 six seven 187 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x189 (six : SixAt25) (seven : SevenAt29) : ManyGap 189 29 2337960600109384809137765329919 :=
  improve (k:=26) (by decide) (by decide) (bound29x188 six seven) (range28 six seven 188 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x190 (six : SixAt25) (seven : SevenAt29) : ManyGap 190 29 1937785552332036363614040111767 :=
  improve (k:=26) (by decide) (by decide) (bound29x189 six seven) (range28 six seven 189 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x191 (six : SixAt25) (seven : SevenAt29) : ManyGap 191 29 1459218869926338321956092848029 :=
  improve (k:=26) (by decide) (by decide) (bound29x190 six seven) (range28 six seven 190 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x192 (six : SixAt25) (seven : SevenAt29) : ManyGap 192 29 887606246245455935650854268430 :=
  improve (k:=26) (by decide) (by decide) (bound29x191 six seven) (range28 six seven 191 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x193 (six : SixAt25) (seven : SevenAt29) : ManyGap 193 29 205683223545237472859764080695 :=
  improve (k:=26) (by decide) (by decide) (bound29x192 six seven) (range28 six seven 192 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound29x194 (six : SixAt25) (seven : SevenAt29) : ManyGap 194 29 194 :=
  advance (k:=26) (by decide) (bound29x193 six seven) (range28 six seven 193 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range29 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 194, ManyGap n 29 194 :=
  many_up (k:=26) (by decide) (by decide) (bound29x194 six seven)
    (fun j hj => single28 six seven j (by omega))

theorem ready29 (six : SixAt25) (seven : SevenAt29) (hn : 191 ≤ n) :
    ∃ d, ManyGap n 29 d ∧ d ≤ (n-33).choose 27 := by
  by_cases e191 : n = 191
  · subst n
    exact ⟨_,(bound29x191 six seven),by decide +kernel⟩
  by_cases e192 : n = 192
  · subst n
    exact ⟨_,(bound29x192 six seven),by decide +kernel⟩
  by_cases e193 : n = 193
  · subst n
    exact ⟨_,(bound29x193 six seven),by decide +kernel⟩
  have hm : 194 ≤ n := by omega
  exact ⟨_,range29 six seven n hm,
    Nat.le_trans (by decide +kernel : 194 ≤ Nat.choose 161 27)
      (Nat.choose_le_choose 27 (Nat.sub_le_sub_right hm 33))⟩

theorem single29 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 191, Omit n 29 32 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready29 six seven hn
  exact ceiling_of_many (k:=28) (by omega) le_rfl h c

theorem restricted29 (six : SixAt25) (seven : SevenAt29)
    (hn : 191 ≤ n) : MixedResult n 29 := by
  obtain ⟨d,h,c⟩ := ready29 six seven hn
  exact mixed_of_many (k:=28) (by decide) (by omega) le_rfl h c

theorem loss29x185 (six : SixAt25) (seven : SevenAt29) : Margin 185 29 758655527965071663167452517880 :=
  margin_of_many (k:=28) (by decide) (bound29x185 six seven) (by decide +kernel) (by decide +kernel)

theorem loss29x186 (six : SixAt25) (seven : SevenAt29) : Margin 186 29 1865664235540589592728273950463 :=
  margin_of_many (k:=28) (by decide) (bound29x186 six seven) (by decide +kernel) (by decide +kernel)

theorem loss29x187 (six : SixAt25) (seven : SevenAt29) : Margin 187 29 3204892483810902806200785836311 :=
  margin_of_many (k:=28) (by decide) (bound29x187 six seven) (by decide +kernel) (by decide +kernel)

theorem loss29x188 (six : SixAt25) (seven : SevenAt29) : Margin 188 29 4822884189330428928534366194220 :=
  margin_of_many (k:=28) (by decide) (bound29x188 six seven) (by decide +kernel) (by decide +kernel)

theorem loss29x189 (six : SixAt25) (seven : SevenAt29) : Margin 189 29 6775084017629398151546686101506 :=
  margin_of_many (k:=28) (by decide) (bound29x189 six seven) (by decide +kernel) (by decide +kernel)

theorem loss29x190 (six : SixAt25) (seven : SevenAt29) : Margin 190 29 9127458893705715820082731227130 :=
  margin_of_many (k:=28) (by decide) (bound29x190 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary29 (six : SixAt25) (seven : SevenAt29)
    (hn : 185 ≤ n) : StarResult n 29 := by
  by_cases e185 : n = 185
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss29x185 six seven)
  by_cases e186 : n = 186
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss29x186 six seven)
  by_cases e187 : n = 187
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss29x187 six seven)
  by_cases e188 : n = 188
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss29x188 six seven)
  by_cases e189 : n = 189
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss29x189 six seven)
  by_cases e190 : n = 190
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss29x190 six seven)
  have hm : 191 ≤ n := by omega
  exact stars_of_mixed (k:=28) (restricted29 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary29
#print axioms Erdos1020.Exterior.restricted29
