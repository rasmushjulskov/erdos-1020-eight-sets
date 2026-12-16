import Beyond36

/-! Explicit numerical deductions at rank 37. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound37x148 : ManyGap 148 37 17804002353631457794585213988440860 :=
  at_boundary (r:=37) (by decide) (by decide +kernel)

theorem bound37x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 37 22917829854408955087935611322214903 :=
  advance (k:=34) (by decide) (bound37x148) (bound36x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 37 29422260981926335090181701140342585 :=
  advance (k:=34) (by decide) (bound37x149 six seven) (bound36x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 37 37674215092045961444841472991160281 :=
  advance (k:=34) (by decide) (bound37x150 six seven) (bound36x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 37 48116768762032853342114475667111772 :=
  advance (k:=34) (by decide) (bound37x151 six seven) (bound36x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 37 61298629963692467359268187439804017 :=
  advance (k:=34) (by decide) (bound37x152 six seven) (bound36x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 37 77897710528974945845369040991397557 :=
  advance (k:=34) (by decide) (bound37x153 six seven) (bound36x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 37 98749593654067968669245553413728467 :=
  advance (k:=34) (by decide) (bound37x154 six seven) (bound36x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 37 124881834615866105201995952239305744 :=
  advance (k:=34) (by decide) (bound37x155 six seven) (bound36x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 37 157555196786526239023765525679639207 :=
  advance (k:=34) (by decide) (bound37x156 six seven) (bound36x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 37 198313114513358949019671138750810272 :=
  advance (k:=34) (by decide) (bound37x157 six seven) (bound36x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 37 249040892902695184312563206165726770 :=
  advance (k:=34) (by decide) (bound37x158 six seven) (bound36x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 37 312036405781682848654068030030008835 :=
  advance (k:=34) (by decide) (bound37x159 six seven) (bound36x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 37 390094341256391728706815632520548859 :=
  advance (k:=34) (by decide) (bound37x160 six seven) (bound36x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 37 486606373868115048872624211099196090 :=
  advance (k:=34) (by decide) (bound37x161 six seven) (bound36x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 37 605680018296063438349473831466535027 :=
  advance (k:=34) (by decide) (bound37x162 six seven) (bound36x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 37 752279347183838436208145591890204338 :=
  advance (k:=34) (by decide) (bound37x163 six seven) (bound36x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 37 932391240690074808084574795924061839 :=
  advance (k:=34) (by decide) (bound37x164 six seven) (bound36x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 37 1153221383866429695733845745655584800 :=
  advance (k:=34) (by decide) (bound37x165 six seven) (bound36x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 37 1423424846381414829310142816123375456 :=
  advance (k:=34) (by decide) (bound37x166 six seven) (bound36x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 37 1753376774172463225569151902775522187 :=
  advance (k:=34) (by decide) (bound37x167 six seven) (bound36x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 37 2155489501298563719165192893308256386 :=
  advance (k:=34) (by decide) (bound37x168 six seven) (bound36x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 37 2644583259716481371960431273340034994 :=
  advance (k:=34) (by decide) (bound37x169 six seven) (bound36x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 37 3238318632095749997020755706154398572 :=
  advance (k:=34) (by decide) (bound37x170 six seven) (bound36x170 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 37 3957699965204294752499976193076411930 :=
  advance (k:=34) (by decide) (bound37x171 six seven) (bound36x171 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 37 4827660145643291574409220547693937408 :=
  advance (k:=34) (by decide) (bound37x172 six seven) (bound36x172 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 37 5877738442096563654798089681612396644 :=
  advance (k:=34) (by decide) (bound37x173 six seven) (bound36x173 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 37 7142864544335986197586430359360447719 :=
  advance (k:=34) (by decide) (bound37x174 six seven) (bound36x174 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 37 8664263483458877207469473673516740387 :=
  advance (k:=34) (by decide) (bound37x175 six seven) (bound36x175 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 37 10490497803227199538713923108866029835 :=
  advance (k:=34) (by decide) (bound37x176 six seven) (bound36x176 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 37 12678665169997498672209160296129100224 :=
  advance (k:=34) (by decide) (bound37x177 six seven) (bound36x177 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x179 (six : SixAt25) (seven : SevenAt29) : ManyGap 179 37 15295771557142654732600515771704986467 :=
  advance (k:=34) (by decide) (bound37x178 six seven) (bound36x178 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x180 (six : SixAt25) (seven : SevenAt29) : ManyGap 180 37 18420302214514401553554072876292167603 :=
  advance (k:=34) (by decide) (bound37x179 six seven) (bound36x179 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x181 (six : SixAt25) (seven : SevenAt29) : ManyGap 181 37 22144014826035552895986789496284501595 :=
  advance (k:=34) (by decide) (bound37x180 six seven) (bound36x180 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x182 (six : SixAt25) (seven : SevenAt29) : ManyGap 182 37 26573981556019022335314776514571498452 :=
  advance (k:=34) (by decide) (bound37x181 six seven) (bound36x181 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x183 (six : SixAt25) (seven : SevenAt29) : ManyGap 183 37 31834909068830354791597350719364163456 :=
  advance (k:=34) (by decide) (bound37x182 six seven) (bound36x182 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x184 (six : SixAt25) (seven : SevenAt29) : ManyGap 184 37 38071768051911595001389528422467595340 :=
  advance (k:=34) (by decide) (bound37x183 six seven) (bound36x183 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x185 (six : SixAt25) (seven : SevenAt29) : ManyGap 185 37 45452766245799396333693638050448236856 :=
  advance (k:=34) (by decide) (bound37x184 six seven) (bound36x184 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x186 (six : SixAt25) (seven : SevenAt29) : ManyGap 186 37 54172701443765039868501851394145523606 :=
  advance (k:=34) (by decide) (bound37x185 six seven) (bound36x185 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x187 (six : SixAt25) (seven : SevenAt29) : ManyGap 187 37 64456733314196368438721627177425158135 :=
  advance (k:=34) (by decide) (bound37x186 six seven) (bound36x186 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x188 (six : SixAt25) (seven : SevenAt29) : ManyGap 188 37 76564615155690732694737788073319127881 :=
  advance (k:=34) (by decide) (bound37x187 six seven) (bound36x187 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x189 (six : SixAt25) (seven : SevenAt29) : ManyGap 189 37 90795428739393803969528156632115048021 :=
  advance (k:=34) (by decide) (bound37x188 six seven) (bound36x188 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x190 (six : SixAt25) (seven : SevenAt29) : ManyGap 190 37 107492867130597590511237658665627661522 :=
  advance (k:=34) (by decide) (bound37x189 six seven) (bound36x189 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x191 (six : SixAt25) (seven : SevenAt29) : ManyGap 191 37 127051111697869721838254479341346558228 :=
  advance (k:=34) (by decide) (bound37x190 six seven) (bound36x190 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x192 (six : SixAt25) (seven : SevenAt29) : ManyGap 192 37 149921350275810123595511224102830650238 :=
  advance (k:=34) (by decide) (bound37x191 six seven) (bound36x191 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x193 (six : SixAt25) (seven : SevenAt29) : ManyGap 193 37 176618983482175986681243794220792313030 :=
  advance (k:=34) (by decide) (bound37x192 six seven) (bound36x192 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x194 (six : SixAt25) (seven : SevenAt29) : ManyGap 194 37 207731565304904662772200523275341756923 :=
  advance (k:=34) (by decide) (bound37x193 six seven) (bound36x193 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x195 (six : SixAt25) (seven : SevenAt29) : ManyGap 195 37 243927522079493581228564883522592537158 :=
  advance (k:=34) (by decide) (bound37x194 six seven) (bound36x194 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x196 (six : SixAt25) (seven : SevenAt29) : ManyGap 196 37 285965690644812731319687979391994850419 :=
  advance (k:=34) (by decide) (bound37x195 six seven) (bound36x195 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x197 (six : SixAt25) (seven : SevenAt29) : ManyGap 197 37 334705711523791401402187039829010791869 :=
  advance (k:=34) (by decide) (bound37x196 six seven) (bound36x196 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x198 (six : SixAt25) (seven : SevenAt29) : ManyGap 198 37 391119306099826624481912880933856312526 :=
  advance (k:=34) (by decide) (bound37x197 six seven) (bound36x197 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x199 (six : SixAt25) (seven : SevenAt29) : ManyGap 199 37 456302457562964689006144802457079162126 :=
  advance (k:=34) (by decide) (bound37x198 six seven) (bound36x198 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x200 (six : SixAt25) (seven : SevenAt29) : ManyGap 200 37 531488503420661150336792902372017226609 :=
  advance (k:=34) (by decide) (bound37x199 six seven) (bound36x199 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x201 (six : SixAt25) (seven : SevenAt29) : ManyGap 201 37 618062132057496052732546815155152138611 :=
  advance (k:=34) (by decide) (bound37x200 six seven) (bound36x200 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x202 (six : SixAt25) (seven : SevenAt29) : ManyGap 202 37 717574257141444760419235356506533676731 :=
  advance (k:=34) (by decide) (bound37x201 six seven) (bound36x201 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x203 (six : SixAt25) (seven : SevenAt29) : ManyGap 203 37 831757721197509735334576918882967883480 :=
  advance (k:=34) (by decide) (bound37x202 six seven) (bound36x202 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x204 (six : SixAt25) (seven : SevenAt29) : ManyGap 204 37 962543752667864284998210159888001948351 :=
  advance (k:=34) (by decide) (bound37x203 six seven) (bound36x203 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x205 (six : SixAt25) (seven : SevenAt29) : ManyGap 205 37 1112079068380295727940057728917943305072 :=
  advance (k:=34) (by decide) (bound37x204 six seven) (bound36x204 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x206 (six : SixAt25) (seven : SevenAt29) : ManyGap 206 37 1282743474522809400752203630150340091255 :=
  advance (k:=34) (by decide) (bound37x205 six seven) (bound36x205 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x207 (six : SixAt25) (seven : SevenAt29) : ManyGap 207 37 1477167772752888860424805175984860135255 :=
  advance (k:=34) (by decide) (bound37x206 six seven) (bound36x206 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x208 (six : SixAt25) (seven : SevenAt29) : ManyGap 208 37 1698251722515508594320702682274669117316 :=
  advance (k:=34) (by decide) (bound37x207 six seven) (bound36x207 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x209 (six : SixAt25) (seven : SevenAt29) : ManyGap 209 37 1949181749615456041287134333467793703854 :=
  advance (k:=34) (by decide) (bound37x208 six seven) (bound36x208 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x210 (six : SixAt25) (seven : SevenAt29) : ManyGap 210 37 2233448028836156951774712235154601308335 :=
  advance (k:=34) (by decide) (bound37x209 six seven) (bound36x209 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x211 (six : SixAt25) (seven : SevenAt29) : ManyGap 211 37 2554860494171363072590483735848007798862 :=
  advance (k:=34) (by decide) (bound37x210 six seven) (bound36x210 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x212 (six : SixAt25) (seven : SevenAt29) : ManyGap 212 37 2917563241835914346444003258690163677457 :=
  advance (k:=34) (by decide) (bound37x211 six seven) (bound36x211 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x213 (six : SixAt25) (seven : SevenAt29) : ManyGap 213 37 3326046686058814954006829386433023113520 :=
  advance (k:=34) (by decide) (bound37x212 six seven) (bound36x212 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x214 (six : SixAt25) (seven : SevenAt29) : ManyGap 214 37 3785156702696131965446726164924105746125 :=
  advance (k:=34) (by decide) (bound37x213 six seven) (bound36x213 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x215 (six : SixAt25) (seven : SevenAt29) : ManyGap 215 37 4300099847366328003466236093779058647151 :=
  advance (k:=34) (by decide) (bound37x214 six seven) (bound36x214 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x216 (six : SixAt25) (seven : SevenAt29) : ManyGap 216 37 4876443558926748606677183622689409053212 :=
  advance (k:=34) (by decide) (bound37x215 six seven) (bound36x215 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x217 (six : SixAt25) (seven : SevenAt29) : ManyGap 217 37 5520110318753629159337416774240632477582 :=
  advance (k:=34) (by decide) (bound37x216 six seven) (bound36x216 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x218 (six : SixAt25) (seven : SevenAt29) : ManyGap 218 37 6237364571176062641840481286243437175315 :=
  advance (k:=34) (by decide) (bound37x217 six seven) (bound36x217 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x219 (six : SixAt25) (seven : SevenAt29) : ManyGap 219 37 7034790983959003845484603889504631097880 :=
  advance (k:=34) (by decide) (bound37x218 six seven) (bound36x218 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x220 (six : SixAt25) (seven : SevenAt29) : ManyGap 220 37 7919262360157242125322986545245773204867 :=
  advance (k:=34) (by decide) (bound37x219 six seven) (bound36x219 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x221 (six : SixAt25) (seven : SevenAt29) : ManyGap 221 37 8897895196829609204480611081469397651258 :=
  advance (k:=34) (by decide) (bound37x220 six seven) (bound36x220 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x222 (six : SixAt25) (seven : SevenAt29) : ManyGap 222 37 9977990513683855584381894088952342554807 :=
  advance (k:=34) (by decide) (bound37x221 six seven) (bound36x221 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x223 (six : SixAt25) (seven : SevenAt29) : ManyGap 223 37 11166957136018588434111406806946657809419 :=
  advance (k:=34) (by decide) (bound37x222 six seven) (bound36x222 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x224 (six : SixAt25) (seven : SevenAt29) : ManyGap 224 37 12472216158137946096180442628679324142189 :=
  advance (k:=34) (by decide) (bound37x223 six seven) (bound36x223 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x225 (six : SixAt25) (seven : SevenAt29) : ManyGap 225 37 13901086682208975114909191293736259715869 :=
  advance (k:=34) (by decide) (bound37x224 six seven) (bound36x224 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x226 (six : SixAt25) (seven : SevenAt29) : ManyGap 226 37 15460649307926048682635904399868069119983 :=
  advance (k:=34) (by decide) (bound37x225 six seven) (bound36x225 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x227 (six : SixAt25) (seven : SevenAt29) : ManyGap 227 37 17157583211875391415814931527441196534630 :=
  advance (k:=34) (by decide) (bound37x226 six seven) (bound36x226 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x228 (six : SixAt25) (seven : SevenAt29) : ManyGap 228 37 18997971908900908474216110442730662301375 :=
  advance (k:=34) (by decide) (bound37x227 six seven) (bound36x227 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x229 (six : SixAt25) (seven : SevenAt29) : ManyGap 229 37 20987071912829304063897771938412010841768 :=
  advance (k:=34) (by decide) (bound37x228 six seven) (bound36x228 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x230 (six : SixAt25) (seven : SevenAt29) : ManyGap 230 37 23129037489503388314310975395248673540331 :=
  advance (k:=34) (by decide) (bound37x229 six seven) (bound36x229 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x231 (six : SixAt25) (seven : SevenAt29) : ManyGap 231 37 25426593496764040723594651555118621374243 :=
  advance (k:=34) (by decide) (bound37x230 six seven) (bound36x230 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x232 (six : SixAt25) (seven : SevenAt29) : ManyGap 232 37 27880731022822743767429729693804087105329 :=
  advance (k:=34) (by decide) (bound37x231 six seven) (bound36x231 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x233 (six : SixAt25) (seven : SevenAt29) : ManyGap 233 37 30490372387520887303133024374684013181983 :=
  advance (k:=34) (by decide) (bound37x232 six seven) (bound36x232 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x234 (six : SixAt25) (seven : SevenAt29) : ManyGap 234 37 33251973891323289376728779694379937822944 :=
  advance (k:=34) (by decide) (bound37x233 six seven) (bound36x233 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x235 (six : SixAt25) (seven : SevenAt29) : ManyGap 235 37 36159055198288169192960936402151782932640 :=
  advance (k:=34) (by decide) (bound37x234 six seven) (bound36x234 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x236 (six : SixAt25) (seven : SevenAt29) : ManyGap 236 37 39201642335286510082881565420687948887834 :=
  advance (k:=34) (by decide) (bound37x235 six seven) (bound36x235 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x237 (six : SixAt25) (seven : SevenAt29) : ManyGap 237 37 42365609073156516150389445079559414665021 :=
  advance (k:=34) (by decide) (bound37x236 six seven) (bound36x236 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x238 (six : SixAt25) (seven : SevenAt29) : ManyGap 238 37 45631898877144187206884472914930795753388 :=
  advance (k:=34) (by decide) (bound37x237 six seven) (bound36x237 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x239 (six : SixAt25) (seven : SevenAt29) : ManyGap 239 37 48975812661951488757377075212023375829570 :=
  advance (k:=34) (by decide) (bound37x238 six seven) (bound36x238 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x240 (six : SixAt25) (seven : SevenAt29) : ManyGap 240 37 52367914073380935560348089828891118567606 :=
  advance (k:=34) (by decide) (bound37x239 six seven) (bound36x239 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x241 (six : SixAt25) (seven : SevenAt29) : ManyGap 241 37 55773154540585848267447375525648761992079 :=
  advance (k:=34) (by decide) (bound37x240 six seven) (bound36x240 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x242 (six : SixAt25) (seven : SevenAt29) : ManyGap 242 37 59149842872758612338738125258346202600012 :=
  advance (k:=34) (by decide) (bound37x241 six seven) (bound36x241 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x243 (six : SixAt25) (seven : SevenAt29) : ManyGap 243 37 62448432858309642404570422815759464738180 :=
  advance (k:=34) (by decide) (bound37x242 six seven) (bound36x242 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x244 (six : SixAt25) (seven : SevenAt29) : ManyGap 244 37 65610097974883741631069829452539858489110 :=
  advance (k:=34) (by decide) (bound37x243 six seven) (bound36x243 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x245 (six : SixAt25) (seven : SevenAt29) : ManyGap 245 37 68565057285496819437789377188562211226209 :=
  advance (k:=34) (by decide) (bound37x244 six seven) (bound36x244 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x246 (six : SixAt25) (seven : SevenAt29) : ManyGap 246 37 71230610776872787779462300623317493590324 :=
  advance (k:=34) (by decide) (bound37x245 six seven) (bound36x245 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x247 (six : SixAt25) (seven : SevenAt29) : ManyGap 247 37 73523273884892071360455806449267975148954 :=
  advance (k:=34) (by decide) (bound37x246 six seven) (bound36x246 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x248 (six : SixAt25) (seven : SevenAt29) : ManyGap 248 37 75372436607539069633755129538911646327679 :=
  advance (k:=34) (by decide) (bound37x247 six seven) (bound36x247 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x249 (six : SixAt25) (seven : SevenAt29) : ManyGap 249 37 76694597908199580210036793872799447416623 :=
  advance (k:=34) (by decide) (bound37x248 six seven) (bound36x248 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x250 (six : SixAt25) (seven : SevenAt29) : ManyGap 250 37 77391098798539980690440266775835744895390 :=
  advance (k:=34) (by decide) (bound37x249 six seven) (bound36x249 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x251 (six : SixAt25) (seven : SevenAt29) : ManyGap 251 37 77345471827528437632231075151125144209028 :=
  advance (k:=34) (by decide) (bound37x250 six seven) (bound36x250 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x252 (six : SixAt25) (seven : SevenAt29) : ManyGap 252 37 76420344584904598720265121084278594863253 :=
  advance (k:=34) (by decide) (bound37x251 six seven) (bound36x251 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x253 (six : SixAt25) (seven : SevenAt29) : ManyGap 253 37 74453825084285920595167512411920809870693 :=
  advance (k:=34) (by decide) (bound37x252 six seven) (bound36x252 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x254 (six : SixAt25) (seven : SevenAt29) : ManyGap 254 37 71255285689016902412596374514634422502856 :=
  improve (k:=34) (by decide) (by decide) (bound37x253 six seven) (bound36x253 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x255 (six : SixAt25) (seven : SevenAt29) : ManyGap 255 37 67039328553830703868349739441243360719358 :=
  improve (k:=34) (by decide) (by decide) (bound37x254 six seven) (bound36x254 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x256 (six : SixAt25) (seven : SevenAt29) : ManyGap 256 37 62034617007191696213102764826185525257818 :=
  improve (k:=34) (by decide) (by decide) (bound37x255 six seven) (range36 six seven 255 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x257 (six : SixAt25) (seven : SevenAt29) : ManyGap 257 37 56098714151111404464359994060499514046822 :=
  improve (k:=34) (by decide) (by decide) (bound37x256 six seven) (range36 six seven 256 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x258 (six : SixAt25) (seven : SevenAt29) : ManyGap 258 37 49064377337007599055620364337386229154636 :=
  improve (k:=34) (by decide) (by decide) (bound37x257 six seven) (range36 six seven 257 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x259 (six : SixAt25) (seven : SevenAt29) : ManyGap 259 37 40735395994065184042379460306147556214950 :=
  improve (k:=34) (by decide) (by decide) (bound37x258 six seven) (range36 six seven 258 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x260 (six : SixAt25) (seven : SevenAt29) : ManyGap 260 37 30881757277020011205822428539975574934006 :=
  improve (k:=34) (by decide) (by decide) (bound37x259 six seven) (range36 six seven 259 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x261 (six : SixAt25) (seven : SevenAt29) : ManyGap 261 37 19234035162302964493120625466638785637054 :=
  improve (k:=34) (by decide) (by decide) (bound37x260 six seven) (range36 six seven 260 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x262 (six : SixAt25) (seven : SevenAt29) : ManyGap 262 37 5476883058306452627724795065059900640608 :=
  improve (k:=34) (by decide) (by decide) (bound37x261 six seven) (range36 six seven 261 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound37x263 (six : SixAt25) (seven : SevenAt29) : ManyGap 263 37 263 :=
  advance (k:=34) (by decide) (bound37x262 six seven) (range36 six seven 262 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range37 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 263, ManyGap n 37 263 :=
  many_up (k:=34) (by decide) (by decide) (bound37x263 six seven)
    (fun j hj => single36 six seven j (by omega))

theorem ready37 (six : SixAt25) (seven : SevenAt29) (hn : 260 ≤ n) :
    ∃ d, ManyGap n 37 d ∧ d ≤ (n-41).choose 35 := by
  by_cases e260 : n = 260
  · subst n
    exact ⟨_,(bound37x260 six seven),by decide +kernel⟩
  by_cases e261 : n = 261
  · subst n
    exact ⟨_,(bound37x261 six seven),by decide +kernel⟩
  by_cases e262 : n = 262
  · subst n
    exact ⟨_,(bound37x262 six seven),by decide +kernel⟩
  have hm : 263 ≤ n := by omega
  exact ⟨_,range37 six seven n hm,
    Nat.le_trans (by decide +kernel : 263 ≤ Nat.choose 222 35)
      (Nat.choose_le_choose 35 (Nat.sub_le_sub_right hm 41))⟩

theorem single37 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 260, Omit n 37 40 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready37 six seven hn
  exact ceiling_of_many (k:=36) (by omega) le_rfl h c

theorem restricted37 (six : SixAt25) (seven : SevenAt29)
    (hn : 260 ≤ n) : MixedResult n 37 := by
  obtain ⟨d,h,c⟩ := ready37 six seven hn
  exact mixed_of_many (k:=36) (by decide) (by omega) le_rfl h c

theorem loss37x253 (six : SixAt25) (seven : SevenAt29) : Margin 253 37 16002563067431810106731476657950343468489 :=
  margin_of_many (k:=36) (by decide) (bound37x253 six seven) (by decide +kernel) (by decide +kernel)

theorem loss37x254 (six : SixAt25) (seven : SevenAt29) : Margin 254 37 37422180785396913748139178212468120597894 :=
  margin_of_many (k:=36) (by decide) (bound37x254 six seven) (by decide +kernel) (by decide +kernel)

theorem loss37x255 (six : SixAt25) (seven : SevenAt29) : Margin 255 37 63407630869781893254728461210903812467540 :=
  margin_of_many (k:=36) (by decide) (bound37x255 six seven) (by decide +kernel) (by decide +kernel)

theorem loss37x256 (six : SixAt25) (seven : SevenAt29) : Margin 256 37 94397792500805880416564718824397339798980 :=
  margin_of_many (k:=36) (by decide) (bound37x256 six seven) (by decide +kernel) (by decide +kernel)

theorem loss37x257 (six : SixAt25) (seven : SevenAt29) : Margin 257 37 131323856987910159327143747203576878341670 :=
  margin_of_many (k:=36) (by decide) (bound37x257 six seven) (by decide +kernel) (by decide +kernel)

theorem loss37x258 (six : SixAt25) (seven : SevenAt29) : Margin 258 37 175284258289118243646462405305869701776800 :=
  margin_of_many (k:=36) (by decide) (bound37x258 six seven) (by decide +kernel) (by decide +kernel)

theorem loss37x259 (six : SixAt25) (seven : SevenAt29) : Margin 259 37 227573640933268742979021967439401198151870 :=
  margin_of_many (k:=36) (by decide) (bound37x259 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary37 (six : SixAt25) (seven : SevenAt29)
    (hn : 253 ≤ n) : StarResult n 37 := by
  by_cases e253 : n = 253
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss37x253 six seven)
  by_cases e254 : n = 254
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss37x254 six seven)
  by_cases e255 : n = 255
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss37x255 six seven)
  by_cases e256 : n = 256
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss37x256 six seven)
  by_cases e257 : n = 257
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss37x257 six seven)
  by_cases e258 : n = 258
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss37x258 six seven)
  by_cases e259 : n = 259
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss37x259 six seven)
  have hm : 260 ≤ n := by omega
  exact stars_of_mixed (k:=36) (restricted37 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary37
#print axioms Erdos1020.Exterior.restricted37
