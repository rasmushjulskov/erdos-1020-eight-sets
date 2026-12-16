import Beyond37

/-! Explicit numerical deductions at rank 38. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound38x152 : ManyGap 152 38 166658223495549012552643802753188920 :=
  at_boundary (r:=38) (by decide) (by decide +kernel)

theorem bound38x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 38 214774873239612580535663313544064318 :=
  advance (k:=35) (by decide) (bound38x152) (bound37x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 38 276073330456800437576095658439343436 :=
  advance (k:=35) (by decide) (bound38x153 six seven) (bound37x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 38 353970791252122808796920575410328929 :=
  advance (k:=35) (by decide) (bound38x154 six seven) (bound37x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 38 452720025278624202119480410714950492 :=
  advance (k:=35) (by decide) (bound38x155 six seven) (bound37x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 38 577601343985816780607690643183641466 :=
  advance (k:=35) (by decide) (bound38x156 six seven) (bound37x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 38 735155803426325259023646372664373226 :=
  advance (k:=35) (by decide) (bound38x157 six seven) (bound37x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 38 933467867957049322319128985605206426 :=
  advance (k:=35) (by decide) (bound38x158 six seven) (bound37x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 38 1182507271026267406968669141634249654 :=
  advance (k:=35) (by decide) (bound38x159 six seven) (bound37x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 38 1494541570267805075489181704259666727 :=
  advance (k:=35) (by decide) (bound38x160 six seven) (bound37x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 38 1884632943217628595825987359982836285 :=
  advance (k:=35) (by decide) (bound38x161 six seven) (bound37x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 38 2371235148541185740671110688437850791 :=
  advance (k:=35) (by decide) (bound38x162 six seven) (bound37x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 38 2976909332042011446718017892466166134 :=
  advance (k:=35) (by decide) (bound38x163 six seven) (bound37x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 38 3729180538554671356010683293961239998 :=
  advance (k:=35) (by decide) (bound38x164 six seven) (bound37x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 38 4661560457447971988950467442498189998 :=
  advance (k:=35) (by decide) (bound38x165 six seven) (bound37x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 38 5814766144287986615860228880385759502 :=
  advance (k:=35) (by decide) (bound38x166 six seven) (bound37x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 38 7238169294058371001483235934570171508 :=
  advance (k:=35) (by decide) (bound38x167 six seven) (bound37x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 38 8991516168742287547566713034976120245 :=
  advance (k:=35) (by decide) (bound38x168 six seven) (bound37x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 38 11146964587516464912554755119585814306 :=
  advance (k:=35) (by decide) (bound38x169 six seven) (bound37x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 38 13791491561868638860752834886843078100 :=
  advance (k:=35) (by decide) (bound38x170 six seven) (bound37x170 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 38 17029733298330288503808144392293254272 :=
  advance (k:=35) (by decide) (bound38x171 six seven) (bound37x171 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 38 20987328502942166233670852339713282402 :=
  advance (k:=35) (by decide) (bound38x172 six seven) (bound37x172 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 38 25814846315491413142558055907514988510 :=
  advance (k:=35) (by decide) (bound38x173 six seven) (bound37x173 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 38 31692391895636764863919982290453908354 :=
  advance (k:=35) (by decide) (bound38x174 six seven) (bound37x174 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 38 38834995800357708334964526979763626273 :=
  advance (k:=35) (by decide) (bound38x175 six seven) (bound37x175 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 38 47498907960122462861331979614004885900 :=
  advance (k:=35) (by decide) (bound38x176 six seven) (bound37x176 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 38 57988933409972910967708095169482769355 :=
  advance (k:=35) (by decide) (bound38x177 six seven) (bound37x177 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x179 (six : SixAt25) (seven : SevenAt29) : ManyGap 179 38 70666965092400809278419377109411002699 :=
  advance (k:=35) (by decide) (bound38x178 six seven) (bound37x178 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x180 (six : SixAt25) (seven : SevenAt29) : ManyGap 180 38 85961889150735206042637570973218227486 :=
  advance (k:=35) (by decide) (bound38x179 six seven) (bound37x179 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x181 (six : SixAt25) (seven : SevenAt29) : ManyGap 181 38 104381060299143344238210523704310247609 :=
  advance (k:=35) (by decide) (bound38x180 six seven) (bound37x180 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x182 (six : SixAt25) (seven : SevenAt29) : ManyGap 182 38 126523569203830519674816319903824437904 :=
  advance (k:=35) (by decide) (bound38x181 six seven) (bound37x181 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x183 (six : SixAt25) (seven : SevenAt29) : ManyGap 183 38 153095550441681131196160871360044428516 :=
  advance (k:=35) (by decide) (bound38x182 six seven) (bound37x182 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x184 (six : SixAt25) (seven : SevenAt29) : ManyGap 184 38 184927808600330462799341967471226849132 :=
  advance (k:=35) (by decide) (bound38x183 six seven) (bound37x183 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x185 (six : SixAt25) (seven : SevenAt29) : ManyGap 185 38 222996071504421617221614041851195923232 :=
  advance (k:=35) (by decide) (bound38x184 six seven) (bound37x184 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x186 (six : SixAt25) (seven : SevenAt29) : ManyGap 186 38 268444213419288129445232972596941827948 :=
  advance (k:=35) (by decide) (bound38x185 six seven) (bound37x185 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x187 (six : SixAt25) (seven : SevenAt29) : ManyGap 187 38 322610827374085147163753289540204444034 :=
  advance (k:=35) (by decide) (bound38x186 six seven) (bound37x186 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x188 (six : SixAt25) (seven : SevenAt29) : ManyGap 188 38 387059564384579526547106279497238115289 :=
  advance (k:=35) (by decide) (bound38x187 six seven) (bound37x187 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x189 (six : SixAt25) (seven : SevenAt29) : ManyGap 189 38 463613698197434364747997608009574479290 :=
  advance (k:=35) (by decide) (bound38x188 six seven) (bound37x188 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x190 (six : SixAt25) (seven : SevenAt29) : ManyGap 190 38 554395416997917909173668738061411528131 :=
  advance (k:=35) (by decide) (bound38x189 six seven) (bound37x189 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x191 (six : SixAt25) (seven : SevenAt29) : ManyGap 191 38 661870387998882473709529417154892201173 :=
  advance (k:=35) (by decide) (bound38x190 six seven) (bound37x190 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x192 (six : SixAt25) (seven : SevenAt29) : ManyGap 192 38 788898186520318624611523667672692836081 :=
  advance (k:=35) (by decide) (bound38x191 six seven) (bound37x191 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x193 (six : SixAt25) (seven : SevenAt29) : ManyGap 193 38 938789227494055279934823317489552784519 :=
  advance (k:=35) (by decide) (bound38x192 six seven) (bound37x192 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x194 (six : SixAt25) (seven : SevenAt29) : ManyGap 194 38 1115368883535616960780094396743294518249 :=
  advance (k:=35) (by decide) (bound38x193 six seven) (bound37x193 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x195 (six : SixAt25) (seven : SevenAt29) : ManyGap 195 38 1323049518860326100867224843752052510372 :=
  advance (k:=35) (by decide) (bound38x194 six seven) (bound37x194 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x196 (six : SixAt25) (seven : SevenAt29) : ManyGap 196 38 1566911211231375469263491703164113904730 :=
  advance (k:=35) (by decide) (bound38x195 six seven) (bound37x195 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x197 (six : SixAt25) (seven : SevenAt29) : ManyGap 197 38 1852791973425170666743980379845608700549 :=
  advance (k:=35) (by decide) (bound38x196 six seven) (bound37x196 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x198 (six : SixAt25) (seven : SevenAt29) : ManyGap 198 38 2187388319712234182573766577710967725718 :=
  advance (k:=35) (by decide) (bound38x197 six seven) (bound37x197 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x199 (six : SixAt25) (seven : SevenAt29) : ManyGap 199 38 2578367049570945296427211944332949619044 :=
  advance (k:=35) (by decide) (bound38x198 six seven) (bound37x198 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x200 (six : SixAt25) (seven : SevenAt29) : ManyGap 200 38 3034489137863837107403495883343039164970 :=
  advance (k:=35) (by decide) (bound38x199 six seven) (bound37x199 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x201 (six : SixAt25) (seven : SevenAt29) : ManyGap 201 38 3565746625119268696593234833417834023379 :=
  advance (k:=35) (by decide) (bound38x200 six seven) (bound37x200 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x202 (six : SixAt25) (seven : SevenAt29) : ManyGap 202 38 4183513389910664025888074110800805562978 :=
  advance (k:=35) (by decide) (bound38x201 six seven) (bound37x201 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x203 (six : SixAt25) (seven : SevenAt29) : ManyGap 203 38 4900710654074293617930976199723473403933 :=
  advance (k:=35) (by decide) (bound38x202 six seven) (bound37x202 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x204 (six : SixAt25) (seven : SevenAt29) : ManyGap 204 38 5731988016671555735742165594584367018037 :=
  advance (k:=35) (by decide) (bound38x203 six seven) (bound37x203 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x205 (six : SixAt25) (seven : SevenAt29) : ManyGap 205 38 6693920729425811891787323001437309707802 :=
  advance (k:=35) (by decide) (bound38x204 six seven) (bound37x204 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x206 (six : SixAt25) (seven : SevenAt29) : ManyGap 206 38 7805223809172574345948891491055346303503 :=
  advance (k:=35) (by decide) (bound38x205 six seven) (bound37x205 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x207 (six : SixAt25) (seven : SevenAt29) : ManyGap 207 38 9086983424894460229888785610226291726518 :=
  advance (k:=35) (by decide) (bound38x206 six seven) (bound37x206 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x208 (six : SixAt25) (seven : SevenAt29) : ManyGap 208 38 10562905790123202966837245559812998267415 :=
  advance (k:=35) (by decide) (bound38x207 six seven) (bound37x207 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x209 (six : SixAt25) (seven : SevenAt29) : ManyGap 209 38 12259583526316547087601156137022731219873 :=
  advance (k:=35) (by decide) (bound38x208 six seven) (bound37x208 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x210 (six : SixAt25) (seven : SevenAt29) : ManyGap 210 38 14206779133212294284324573908523488486414 :=
  advance (k:=35) (by decide) (bound38x209 six seven) (bound37x209 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x211 (six : SixAt25) (seven : SevenAt29) : ManyGap 211 38 16437724806218370303782261880324870443981 :=
  advance (k:=35) (by decide) (bound38x210 six seven) (bound37x210 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x212 (six : SixAt25) (seven : SevenAt29) : ManyGap 212 38 18989437365831521542671826748929875904159 :=
  advance (k:=35) (by decide) (bound38x211 six seven) (bound37x211 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x213 (six : SixAt25) (seven : SevenAt29) : ManyGap 213 38 21903046494746755171174431918278219570830 :=
  advance (k:=35) (by decide) (bound38x212 six seven) (bound37x212 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x214 (six : SixAt25) (seven : SevenAt29) : ManyGap 214 38 25224133796812467745017854453019923751539 :=
  advance (k:=35) (by decide) (bound38x213 six seven) (bound37x213 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x215 (six : SixAt25) (seven : SevenAt29) : ManyGap 215 38 29003079377134545563831308772879665353568 :=
  advance (k:=35) (by decide) (bound38x214 six seven) (bound37x214 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x216 (six : SixAt25) (seven : SevenAt29) : ManyGap 216 38 33295411669448346043092397865344660139413 :=
  advance (k:=35) (by decide) (bound38x215 six seven) (bound37x215 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x217 (six : SixAt25) (seven : SevenAt29) : ManyGap 217 38 38162155075893230133896168247158611451951 :=
  advance (k:=35) (by decide) (bound38x216 six seven) (bound37x216 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x218 (six : SixAt25) (seven : SevenAt29) : ManyGap 218 38 43670168868797725647552200897139660103988 :=
  advance (k:=35) (by decide) (bound38x217 six seven) (bound37x217 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x219 (six : SixAt25) (seven : SevenAt29) : ManyGap 219 38 49892469506575387829221004576935810993383 :=
  advance (k:=35) (by decide) (bound38x218 six seven) (bound37x218 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x220 (six : SixAt25) (seven : SevenAt29) : ManyGap 220 38 56908526971829645146504908590445286389143 :=
  advance (k:=35) (by decide) (bound38x219 six seven) (bound37x219 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x221 (six : SixAt25) (seven : SevenAt29) : ManyGap 221 38 64804523904414469276515523602161864529940 :=
  advance (k:=35) (by decide) (bound38x220 six seven) (bound37x220 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x222 (six : SixAt25) (seven : SevenAt29) : ManyGap 222 38 73673564122832073758160278464879374587233 :=
  advance (k:=35) (by decide) (bound38x221 six seven) (bound37x221 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x223 (six : SixAt25) (seven : SevenAt29) : ManyGap 223 38 83615814542197396573384539875110041778760 :=
  advance (k:=35) (by decide) (bound38x222 six seven) (bound37x222 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x224 (six : SixAt25) (seven : SevenAt29) : ManyGap 224 38 94738561433678664159227984389219988727649 :=
  advance (k:=35) (by decide) (bound38x223 six seven) (bound37x223 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x225 (six : SixAt25) (seven : SevenAt29) : ManyGap 225 38 107156160402183320244950098710183864492008 :=
  advance (k:=35) (by decide) (bound38x224 six seven) (bound37x224 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x226 (six : SixAt25) (seven : SevenAt29) : ManyGap 226 38 120989859204676349182002679463057122402622 :=
  advance (k:=35) (by decide) (bound38x225 six seven) (bound37x225 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x227 (six : SixAt25) (seven : SevenAt29) : ManyGap 227 38 136367468592635837703919083263408165249341 :=
  advance (k:=35) (by decide) (bound38x226 six seven) (bound37x226 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x228 (six : SixAt25) (seven : SevenAt29) : ManyGap 228 38 153422851710356117374670294682142148683959 :=
  advance (k:=35) (by decide) (bound38x227 six seven) (bound37x227 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x229 (six : SixAt25) (seven : SevenAt29) : ManyGap 229 38 172295197092469312280859162604965147156872 :=
  advance (k:=35) (by decide) (bound38x228 six seven) (bound37x228 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x230 (six : SixAt25) (seven : SevenAt29) : ManyGap 230 38 193128033835023210247474238897064095250283 :=
  advance (k:=35) (by decide) (bound38x229 six seven) (bound37x229 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x231 (six : SixAt25) (seven : SevenAt29) : ManyGap 231 38 216067939896810160917828284612692021645462 :=
  advance (k:=35) (by decide) (bound38x230 six seven) (bound37x230 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x232 (six : SixAt25) (seven : SevenAt29) : ManyGap 232 38 241262885525957798680326495078355796465915 :=
  advance (k:=35) (by decide) (bound38x231 six seven) (bound37x231 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x233 (six : SixAt25) (seven : SevenAt29) : ManyGap 233 38 268860227391075461446346504533379510037918 :=
  advance (k:=35) (by decide) (bound38x232 six seven) (bound37x232 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x234 (six : SixAt25) (seven : SevenAt29) : ManyGap 234 38 299004314233513794299952409794349508922950 :=
  advance (k:=35) (by decide) (bound38x233 six seven) (bound37x233 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x235 (six : SixAt25) (seven : SevenAt29) : ManyGap 235 38 331833631680808368359040550267128356859558 :=
  advance (k:=35) (by decide) (bound38x234 six seven) (bound37x234 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x236 (six : SixAt25) (seven : SevenAt29) : ManyGap 236 38 367477400912619180967709217782677928336102 :=
  advance (k:=35) (by decide) (bound38x235 six seven) (bound37x235 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x237 (six : SixAt25) (seven : SevenAt29) : ManyGap 237 38 406051530698118036825942283265587747443068 :=
  advance (k:=35) (by decide) (bound38x236 six seven) (bound37x236 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x238 (six : SixAt25) (seven : SevenAt29) : ManyGap 238 38 447653804561844769434627929271498340720587 :=
  advance (k:=35) (by decide) (bound38x237 six seven) (bound37x237 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x239 (six : SixAt25) (seven : SevenAt29) : ManyGap 239 38 492358164059928748282569663918112124926423 :=
  advance (k:=35) (by decide) (bound38x238 six seven) (bound37x238 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x240 (six : SixAt25) (seven : SevenAt29) : ManyGap 240 38 540208130914860916543759129936830573025821 :=
  advance (k:=35) (by decide) (bound38x239 six seven) (bound37x239 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x241 (six : SixAt25) (seven : SevenAt29) : ManyGap 241 38 591210958420388320301810446261476849355535 :=
  advance (k:=35) (by decide) (bound38x240 six seven) (bound37x240 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x242 (six : SixAt25) (seven : SevenAt29) : ManyGap 242 38 645330700027908371761839831294351458349556 :=
  advance (k:=35) (by decide) (bound38x241 six seven) (bound37x241 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x243 (six : SixAt25) (seven : SevenAt29) : ManyGap 243 38 702480002258762200473043243626295712179808 :=
  advance (k:=35) (by decide) (bound38x242 six seven) (bound37x242 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x244 (six : SixAt25) (seven : SevenAt29) : ManyGap 244 38 762510396079255488019578775554127397725228 :=
  advance (k:=35) (by decide) (bound38x243 six seven) (bound37x243 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x245 (six : SixAt25) (seven : SevenAt29) : ManyGap 245 38 825200822445186570514751342239738988370478 :=
  advance (k:=35) (by decide) (bound38x244 six seven) (bound37x244 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x246 (six : SixAt25) (seven : SevenAt29) : ManyGap 246 38 890244083016160090183848772293323854586977 :=
  advance (k:=35) (by decide) (bound38x245 six seven) (bound37x245 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x247 (six : SixAt25) (seven : SevenAt29) : ManyGap 247 38 957230855074276767781791069674492915696981 :=
  advance (k:=35) (by decide) (bound38x246 six seven) (bound37x246 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x248 (six : SixAt25) (seven : SevenAt29) : ManyGap 248 38 1025645287538599988666662184111618022749195 :=
  advance (k:=35) (by decide) (bound38x247 six seven) (bound37x247 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x249 (six : SixAt25) (seven : SevenAt29) : ManyGap 249 38 1094873606552339040595388652399218604222134 :=
  advance (k:=35) (by decide) (bound38x248 six seven) (bound37x248 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x250 (six : SixAt25) (seven : SevenAt29) : ManyGap 250 38 1164186193781569178045652678641907750361867 :=
  advance (k:=35) (by decide) (bound38x249 six seven) (bound37x249 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x251 (six : SixAt25) (seven : SevenAt29) : ManyGap 251 38 1232716505342536263439182025812158186842217 :=
  advance (k:=35) (by decide) (bound38x250 six seven) (bound37x250 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x252 (six : SixAt25) (seven : SevenAt29) : ManyGap 252 38 1299436295425335893022740416223142916124029 :=
  advance (k:=35) (by decide) (bound38x251 six seven) (bound37x251 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x253 (six : SixAt25) (seven : SevenAt29) : ManyGap 253 38 1363126521296588121061316509160954585311494 :=
  advance (k:=35) (by decide) (bound38x252 six seven) (bound37x252 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x254 (six : SixAt25) (seven : SevenAt29) : ManyGap 254 38 1422343205298713814684420563764106464828849 :=
  advance (k:=35) (by decide) (bound38x253 six seven) (bound37x253 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x255 (six : SixAt25) (seven : SevenAt29) : ManyGap 255 38 1475377412665034631638180374621509497570137 :=
  advance (k:=35) (by decide) (bound38x254 six seven) (bound37x254 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x256 (six : SixAt25) (seven : SevenAt29) : ManyGap 256 38 1520647248269666554544187466137708228203347 :=
  advance (k:=35) (by decide) (bound38x255 six seven) (bound37x255 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x257 (six : SixAt25) (seven : SevenAt29) : ManyGap 257 38 1556696415192473271250700947965458061591265 :=
  advance (k:=35) (by decide) (bound38x256 six seven) (bound37x256 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x258 (six : SixAt25) (seven : SevenAt29) : ManyGap 258 38 1581804967712560688553224684412464048306393 :=
  advance (k:=35) (by decide) (bound38x257 six seven) (bound37x257 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x259 (six : SixAt25) (seven : SevenAt29) : ManyGap 259 38 1593943280562464008698266020370670738918085 :=
  advance (k:=35) (by decide) (bound38x258 six seven) (bound37x258 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x260 (six : SixAt25) (seven : SevenAt29) : ManyGap 260 38 1590718275255321108421326822574525471697651 :=
  advance (k:=35) (by decide) (bound38x259 six seven) (bound37x259 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x261 (six : SixAt25) (seven : SevenAt29) : ManyGap 261 38 1569310649888190620294589688980969550256333 :=
  advance (k:=35) (by decide) (bound38x260 six seven) (bound37x260 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x262 (six : SixAt25) (seven : SevenAt29) : ManyGap 262 38 1526401663689297912618593720547904858236865 :=
  advance (k:=35) (by decide) (bound38x261 six seven) (bound37x261 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x263 (six : SixAt25) (seven : SevenAt29) : ManyGap 263 38 1458087803271691646364500118639924491923745 :=
  improve (k:=35) (by decide) (by decide) (bound38x262 six seven) (bound37x262 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x264 (six : SixAt25) (seven : SevenAt29) : ManyGap 264 38 1370539907691782415617285891265305339973580 :=
  improve (k:=35) (by decide) (by decide) (bound38x263 six seven) (bound37x263 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x265 (six : SixAt25) (seven : SevenAt29) : ManyGap 265 38 1266756621260064535406228641345844156367735 :=
  improve (k:=35) (by decide) (by decide) (bound38x264 six seven) (range37 six seven 264 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x266 (six : SixAt25) (seven : SevenAt29) : ManyGap 266 38 1143828700452125369511678918537134103836560 :=
  improve (k:=35) (by decide) (by decide) (bound38x265 six seven) (range37 six seven 265 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x267 (six : SixAt25) (seven : SevenAt29) : ManyGap 267 38 998343593606882999633634296379457341808151 :=
  improve (k:=35) (by decide) (by decide) (bound38x266 six seven) (range37 six seven 266 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x268 (six : SixAt25) (seven : SevenAt29) : ManyGap 268 38 826301449034050575729321561055060083448894 :=
  improve (k:=35) (by decide) (by decide) (bound38x267 six seven) (range37 six seven 267 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x269 (six : SixAt25) (seven : SevenAt29) : ManyGap 269 38 623017615532163732573547181983615909159887 :=
  improve (k:=35) (by decide) (by decide) (bound38x268 six seven) (range37 six seven 268 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x270 (six : SixAt25) (seven : SevenAt29) : ManyGap 270 38 383009544023716427600978930491619535129305 :=
  improve (k:=35) (by decide) (by decide) (bound38x269 six seven) (range37 six seven 269 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x271 (six : SixAt25) (seven : SevenAt29) : ManyGap 271 38 99865687643400873900441354665382897097648 :=
  improve (k:=35) (by decide) (by decide) (bound38x270 six seven) (range37 six seven 270 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound38x272 (six : SixAt25) (seven : SevenAt29) : ManyGap 272 38 272 :=
  advance (k:=35) (by decide) (bound38x271 six seven) (range37 six seven 271 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range38 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 272, ManyGap n 38 272 :=
  many_up (k:=35) (by decide) (by decide) (bound38x272 six seven)
    (fun j hj => single37 six seven j (by omega))

theorem ready38 (six : SixAt25) (seven : SevenAt29) (hn : 269 ≤ n) :
    ∃ d, ManyGap n 38 d ∧ d ≤ (n-42).choose 36 := by
  by_cases e269 : n = 269
  · subst n
    exact ⟨_,(bound38x269 six seven),by decide +kernel⟩
  by_cases e270 : n = 270
  · subst n
    exact ⟨_,(bound38x270 six seven),by decide +kernel⟩
  by_cases e271 : n = 271
  · subst n
    exact ⟨_,(bound38x271 six seven),by decide +kernel⟩
  have hm : 272 ≤ n := by omega
  exact ⟨_,range38 six seven n hm,
    Nat.le_trans (by decide +kernel : 272 ≤ Nat.choose 230 36)
      (Nat.choose_le_choose 36 (Nat.sub_le_sub_right hm 42))⟩

theorem single38 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 269, Omit n 38 41 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready38 six seven hn
  exact ceiling_of_many (k:=37) (by omega) le_rfl h c

theorem restricted38 (six : SixAt25) (seven : SevenAt29)
    (hn : 269 ≤ n) : MixedResult n 38 := by
  obtain ⟨d,h,c⟩ := ready38 six seven hn
  exact mixed_of_many (k:=37) (by decide) (by omega) le_rfl h c

theorem loss38x261 (six : SixAt25) (seven : SevenAt29) : Margin 261 38 31244466739380700801916570457580586683543 :=
  margin_of_many (k:=37) (by decide) (bound38x261 six seven) (by decide +kernel) (by decide +kernel)

theorem loss38x262 (six : SixAt25) (seven : SevenAt29) : Margin 262 38 394751872509757834831873528769725529445155 :=
  margin_of_many (k:=37) (by decide) (bound38x262 six seven) (by decide +kernel) (by decide +kernel)

theorem loss38x263 (six : SixAt25) (seven : SevenAt29) : Margin 263 38 845807173860044199609044714456489624156941 :=
  margin_of_many (k:=37) (by decide) (bound38x263 six seven) (by decide +kernel) (by decide +kernel)

theorem loss38x264 (six : SixAt25) (seven : SevenAt29) : Margin 264 38 1389887253848546247761154922582932771459500 :=
  margin_of_many (k:=37) (by decide) (bound38x264 six seven) (by decide +kernel) (by decide +kernel)

theorem loss38x265 (six : SixAt25) (seven : SevenAt29) : Margin 265 38 2037750620268766176124322380628837102368167 :=
  margin_of_many (k:=37) (by decide) (bound38x265 six seven) (by decide +kernel) (by decide +kernel)

theorem loss38x266 (six : SixAt25) (seven : SevenAt29) : Margin 266 38 2808541907496925270382039561483451485808272 :=
  margin_of_many (k:=37) (by decide) (bound38x266 six seven) (by decide +kernel) (by decide +kernel)

theorem loss38x267 (six : SixAt25) (seven : SevenAt29) : Margin 267 38 3724818301570326734517801364495742631277049 :=
  margin_of_many (k:=37) (by decide) (bound38x267 six seven) (by decide +kernel) (by decide +kernel)

theorem loss38x268 (six : SixAt25) (seven : SevenAt29) : Margin 268 38 4813136840216560622557875902832431035105346 :=
  margin_of_many (k:=37) (by decide) (bound38x268 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary38 (six : SixAt25) (seven : SevenAt29)
    (hn : 261 ≤ n) : StarResult n 38 := by
  by_cases e261 : n = 261
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss38x261 six seven)
  by_cases e262 : n = 262
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss38x262 six seven)
  by_cases e263 : n = 263
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss38x263 six seven)
  by_cases e264 : n = 264
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss38x264 six seven)
  by_cases e265 : n = 265
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss38x265 six seven)
  by_cases e266 : n = 266
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss38x266 six seven)
  by_cases e267 : n = 267
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss38x267 six seven)
  by_cases e268 : n = 268
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss38x268 six seven)
  have hm : 269 ≤ n := by omega
  exact stars_of_mixed (k:=37) (restricted38 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary38
#print axioms Erdos1020.Exterior.restricted38
