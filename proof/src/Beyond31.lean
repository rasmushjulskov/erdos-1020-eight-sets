import Beyond30

/-! Explicit numerical deductions at rank 31. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound31x124 : ManyGap 124 31 26670856014749159846816066312 :=
  at_boundary (r:=31) (by decide) (by decide +kernel)

theorem bound31x125 (six : SixAt25) (seven : SevenAt29) : ManyGap 125 31 34020523433337854368461628022 :=
  advance (k:=28) (by decide) (bound31x124) (bound30x124 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x126 (six : SixAt25) (seven : SevenAt29) : ManyGap 126 31 43250926352588654435418763929 :=
  advance (k:=28) (by decide) (bound31x125 six seven) (bound30x125 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x127 (six : SixAt25) (seven : SevenAt29) : ManyGap 127 31 54806253133777394950984725945 :=
  advance (k:=28) (by decide) (bound31x126 six seven) (bound30x126 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x128 (six : SixAt25) (seven : SevenAt29) : ManyGap 128 31 69226759953841359639538845158 :=
  advance (k:=28) (by decide) (bound31x127 six seven) (bound30x127 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 31 87167587737554836090265682113 :=
  advance (k:=28) (by decide) (bound31x128 six seven) (bound30x128 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 31 109420858756690422253815097788 :=
  advance (k:=28) (by decide) (bound31x129 six seven) (bound30x129 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x131 (six : SixAt25) (seven : SevenAt29) : ManyGap 131 31 136941545198387622370502195435 :=
  advance (k:=28) (by decide) (bound31x130 six seven) (bound30x130 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x132 (six : SixAt25) (seven : SevenAt29) : ManyGap 132 31 170877660978246889066050568737 :=
  advance (k:=28) (by decide) (bound31x131 six seven) (bound30x131 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 31 212605391282201494547344556047 :=
  advance (k:=28) (by decide) (bound31x132 six seven) (bound30x132 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 31 263769841471066107102678890301 :=
  advance (k:=28) (by decide) (bound31x133 six seven) (bound30x133 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 31 326332157602616264973265623353 :=
  advance (k:=28) (by decide) (bound31x134 six seven) (bound30x134 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 31 402623844232218326730544299757 :=
  advance (k:=28) (by decide) (bound31x135 six seven) (bound30x135 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 31 495409180395162756323026614257 :=
  advance (k:=28) (by decide) (bound31x136 six seven) (bound30x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 31 607956710481890418412788103671 :=
  advance (k:=28) (by decide) (bound31x137 six seven) (bound30x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 31 744120861431158024420737800643 :=
  advance (k:=28) (by decide) (bound31x138 six seven) (bound30x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 31 908434809235395356169689699799 :=
  advance (k:=28) (by decide) (bound31x139 six seven) (bound30x139 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 31 1106215783666652977124918063865 :=
  advance (k:=28) (by decide) (bound31x140 six seven) (bound30x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 31 1343684057323598274430831566393 :=
  advance (k:=28) (by decide) (bound31x141 six seven) (bound30x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 31 1628096909830687086687665178471 :=
  advance (k:=28) (by decide) (bound31x142 six seven) (bound30x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 31 1967898885740222470701878062089 :=
  advance (k:=28) (by decide) (bound31x143 six seven) (bound30x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 31 2372889669871790284234340392805 :=
  advance (k:=28) (by decide) (bound31x144 six seven) (bound30x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 31 2854410879971514012934959553418 :=
  advance (k:=28) (by decide) (bound31x145 six seven) (bound30x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 31 3425553017227696127227208159746 :=
  advance (k:=28) (by decide) (bound31x146 six seven) (bound30x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 31 4101383712531420113901180265056 :=
  advance (k:=28) (by decide) (bound31x147 six seven) (bound30x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 31 4899198250997293982291697503060 :=
  advance (k:=28) (by decide) (bound31x148 six seven) (bound30x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 31 5838793137809236343865909885416 :=
  advance (k:=28) (by decide) (bound31x149 six seven) (bound30x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 31 6942763171279349422371146788186 :=
  advance (k:=28) (by decide) (bound31x150 six seven) (bound30x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 31 8236822097720211433225457519109 :=
  advance (k:=28) (by decide) (bound31x151 six seven) (bound30x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 31 9750146425666780173364805981847 :=
  advance (k:=28) (by decide) (bound31x152 six seven) (bound30x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 31 11515741371369250571108052886442 :=
  advance (k:=28) (by decide) (bound31x153 six seven) (bound30x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 31 13570827170959820495398282883867 :=
  advance (k:=28) (by decide) (bound31x154 six seven) (bound30x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 31 15957243100591767815539369002907 :=
  advance (k:=28) (by decide) (bound31x155 six seven) (bound30x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 31 18721865462359296019589822071341 :=
  advance (k:=28) (by decide) (bound31x156 six seven) (bound30x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 31 21917034483094874973831165234587 :=
  advance (k:=28) (by decide) (bound31x157 six seven) (bound30x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 31 25600983490258261215683963757953 :=
  advance (k:=28) (by decide) (bound31x158 six seven) (bound30x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 31 29838262002284268162949589407057 :=
  advance (k:=28) (by decide) (bound31x159 six seven) (bound30x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 31 34700142574669147507172552550224 :=
  advance (k:=28) (by decide) (bound31x160 six seven) (bound30x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 31 40264999082242983589022468860188 :=
  advance (k:=28) (by decide) (bound31x161 six seven) (bound30x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 31 46618641522613180402655759851952 :=
  advance (k:=28) (by decide) (bound31x162 six seven) (bound30x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 31 53854589313184929411279898384811 :=
  advance (k:=28) (by decide) (bound31x163 six seven) (bound30x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 31 62074261327245864365463149763713 :=
  advance (k:=28) (by decide) (bound31x164 six seven) (bound30x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 31 71387056458914554031909730115487 :=
  advance (k:=28) (by decide) (bound31x165 six seven) (bound30x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 31 81910296508265642556694497025857 :=
  advance (k:=28) (by decide) (bound31x166 six seven) (bound30x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 31 93769002264474871291401249478592 :=
  advance (k:=28) (by decide) (bound31x167 six seven) (bound30x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 31 107095467825662284026268074526817 :=
  advance (k:=28) (by decide) (bound31x168 six seven) (bound30x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 31 122028591247334523239990949092085 :=
  advance (k:=28) (by decide) (bound31x169 six seven) (bound30x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 31 138712911358610010798879855096610 :=
  advance (k:=28) (by decide) (bound31x170 six seven) (bound30x170 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 31 157297290794985637901330095760661 :=
  advance (k:=28) (by decide) (bound31x171 six seven) (bound30x171 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 31 177933173697765429583615575527517 :=
  advance (k:=28) (by decide) (bound31x172 six seven) (bound30x172 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 31 200772383185678583219244240012236 :=
  advance (k:=28) (by decide) (bound31x173 six seven) (bound30x173 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 31 225964459454677203018597943233024 :=
  advance (k:=28) (by decide) (bound31x174 six seven) (bound30x174 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 31 253653447475204055892059406287604 :=
  advance (k:=28) (by decide) (bound31x175 six seven) (bound30x175 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 31 283974026148129670021394074899585 :=
  advance (k:=28) (by decide) (bound31x176 six seven) (bound30x176 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 31 317046850629217959698300323974831 :=
  advance (k:=28) (by decide) (bound31x177 six seven) (bound30x177 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x179 (six : SixAt25) (seven : SevenAt29) : ManyGap 179 31 352972955826132570192850569028230 :=
  advance (k:=28) (by decide) (bound31x178 six seven) (bound30x178 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x180 (six : SixAt25) (seven : SevenAt29) : ManyGap 180 31 391827041219465474415064271450263 :=
  advance (k:=28) (by decide) (bound31x179 six seven) (bound30x179 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x181 (six : SixAt25) (seven : SevenAt29) : ManyGap 181 31 433649986713529424376140263011342 :=
  advance (k:=28) (by decide) (bound31x180 six seven) (bound30x180 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x182 (six : SixAt25) (seven : SevenAt29) : ManyGap 182 31 478441890339897141900258280393537 :=
  advance (k:=28) (by decide) (bound31x181 six seven) (bound30x181 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x183 (six : SixAt25) (seven : SevenAt29) : ManyGap 183 31 526153741234451284934094479933976 :=
  advance (k:=28) (by decide) (bound31x182 six seven) (bound30x182 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x184 (six : SixAt25) (seven : SevenAt29) : ManyGap 184 31 576677473602680235870189283970445 :=
  advance (k:=28) (by decide) (bound31x183 six seven) (bound30x183 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x185 (six : SixAt25) (seven : SevenAt29) : ManyGap 185 31 629834102432192495207302945826636 :=
  advance (k:=28) (by decide) (bound31x184 six seven) (bound30x184 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x186 (six : SixAt25) (seven : SevenAt29) : ManyGap 186 31 685359589229606105141013966393971 :=
  advance (k:=28) (by decide) (bound31x185 six seven) (bound30x185 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x187 (six : SixAt25) (seven : SevenAt29) : ManyGap 187 31 742888024860657230433944302605426 :=
  advance (k:=28) (by decide) (bound31x186 six seven) (bound30x186 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x188 (six : SixAt25) (seven : SevenAt29) : ManyGap 188 31 801932504967122817281581594576418 :=
  advance (k:=28) (by decide) (bound31x187 six seven) (bound30x187 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x189 (six : SixAt25) (seven : SevenAt29) : ManyGap 189 31 861907095703368406530495346923611 :=
  advance (k:=28) (by decide) (bound31x188 six seven) (bound30x188 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x190 (six : SixAt25) (seven : SevenAt29) : ManyGap 190 31 922107618206656992546192254695176 :=
  advance (k:=28) (by decide) (bound31x189 six seven) (bound30x189 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x191 (six : SixAt25) (seven : SevenAt29) : ManyGap 191 31 981688881356265124035220835552531 :=
  advance (k:=28) (by decide) (bound31x190 six seven) (bound30x190 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x192 (six : SixAt25) (seven : SevenAt29) : ManyGap 192 31 1039637738524386796542517556256086 :=
  advance (k:=28) (by decide) (bound31x191 six seven) (bound30x191 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x193 (six : SixAt25) (seven : SevenAt29) : ManyGap 193 31 1094741239858059520480222004774388 :=
  advance (k:=28) (by decide) (bound31x192 six seven) (bound30x192 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x194 (six : SixAt25) (seven : SevenAt29) : ManyGap 194 31 1145549031003419366974847270045576 :=
  advance (k:=28) (by decide) (bound31x193 six seven) (bound30x193 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x195 (six : SixAt25) (seven : SevenAt29) : ManyGap 195 31 1190329009631679537135639076038206 :=
  advance (k:=28) (by decide) (bound31x194 six seven) (bound30x194 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x196 (six : SixAt25) (seven : SevenAt29) : ManyGap 196 31 1227621956872913692640641329904071 :=
  advance (k:=28) (by decide) (bound31x195 six seven) (bound30x195 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x197 (six : SixAt25) (seven : SevenAt29) : ManyGap 197 31 1255933399451964803541331781820738 :=
  advance (k:=28) (by decide) (bound31x196 six seven) (bound30x196 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x198 (six : SixAt25) (seven : SevenAt29) : ManyGap 198 31 1273483727072283467519559063762007 :=
  advance (k:=28) (by decide) (bound31x197 six seven) (bound30x197 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x199 (six : SixAt25) (seven : SevenAt29) : ManyGap 199 31 1278156266223787540003694940447826 :=
  advance (k:=28) (by decide) (bound31x198 six seven) (bound30x198 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x200 (six : SixAt25) (seven : SevenAt29) : ManyGap 200 31 1267436342132240535297500766450891 :=
  advance (k:=28) (by decide) (bound31x199 six seven) (bound30x199 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x201 (six : SixAt25) (seven : SevenAt29) : ManyGap 201 31 1238339840841931420852426533034846 :=
  advance (k:=28) (by decide) (bound31x200 six seven) (bound30x200 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x202 (six : SixAt25) (seven : SevenAt29) : ManyGap 202 31 1187329550099125987373163235886563 :=
  improve (k:=28) (by decide) (by decide) (bound31x201 six seven) (bound30x201 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x203 (six : SixAt25) (seven : SevenAt29) : ManyGap 203 31 1115526590177224044007964590514393 :=
  improve (k:=28) (by decide) (by decide) (bound31x202 six seven) (bound30x202 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x204 (six : SixAt25) (seven : SevenAt29) : ManyGap 204 31 1029537635133973692379124875387803 :=
  improve (k:=28) (by decide) (by decide) (bound31x203 six seven) (range30 six seven 203 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x205 (six : SixAt25) (seven : SevenAt29) : ManyGap 205 31 926679180366788332180217513281309 :=
  improve (k:=28) (by decide) (by decide) (bound31x204 six seven) (range30 six seven 204 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x206 (six : SixAt25) (seven : SevenAt29) : ManyGap 206 31 803782326344965886198405121529391 :=
  improve (k:=28) (by decide) (by decide) (bound31x205 six seven) (range30 six seven 205 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x207 (six : SixAt25) (seven : SevenAt29) : ManyGap 207 31 657108945288770755943729528358093 :=
  improve (k:=28) (by decide) (by decide) (bound31x206 six seven) (range30 six seven 206 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x208 (six : SixAt25) (seven : SevenAt29) : ManyGap 208 31 482254044258605995834603852250533 :=
  improve (k:=28) (by decide) (by decide) (bound31x207 six seven) (range30 six seven 207 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x209 (six : SixAt25) (seven : SevenAt29) : ManyGap 209 31 274032161501155654841844843279773 :=
  improve (k:=28) (by decide) (by decide) (bound31x208 six seven) (range30 six seven 208 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x210 (six : SixAt25) (seven : SevenAt29) : ManyGap 210 31 26345310866055602826412981123569 :=
  improve (k:=28) (by decide) (by decide) (bound31x209 six seven) (range30 six seven 209 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound31x211 (six : SixAt25) (seven : SevenAt29) : ManyGap 211 31 211 :=
  advance (k:=28) (by decide) (bound31x210 six seven) (range30 six seven 210 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range31 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 211, ManyGap n 31 211 :=
  many_up (k:=28) (by decide) (by decide) (bound31x211 six seven)
    (fun j hj => single30 six seven j (by omega))

theorem ready31 (six : SixAt25) (seven : SevenAt29) (hn : 208 ≤ n) :
    ∃ d, ManyGap n 31 d ∧ d ≤ (n-35).choose 29 := by
  by_cases e208 : n = 208
  · subst n
    exact ⟨_,(bound31x208 six seven),by decide +kernel⟩
  by_cases e209 : n = 209
  · subst n
    exact ⟨_,(bound31x209 six seven),by decide +kernel⟩
  by_cases e210 : n = 210
  · subst n
    exact ⟨_,(bound31x210 six seven),by decide +kernel⟩
  have hm : 211 ≤ n := by omega
  exact ⟨_,range31 six seven n hm,
    Nat.le_trans (by decide +kernel : 211 ≤ Nat.choose 176 29)
      (Nat.choose_le_choose 29 (Nat.sub_le_sub_right hm 35))⟩

theorem single31 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 208, Omit n 31 34 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready31 six seven hn
  exact ceiling_of_many (k:=30) (by omega) le_rfl h c

theorem restricted31 (six : SixAt25) (seven : SevenAt29)
    (hn : 208 ≤ n) : MixedResult n 31 := by
  obtain ⟨d,h,c⟩ := ready31 six seven hn
  exact mixed_of_many (k:=30) (by decide) (by omega) le_rfl h c

theorem loss31x201 (six : SixAt25) (seven : SevenAt29) : Margin 201 31 95607546711625732296223761744902 :=
  margin_of_many (k:=30) (by decide) (bound31x201 six seven) (by decide +kernel) (by decide +kernel)

theorem loss31x202 (six : SixAt25) (seven : SevenAt29) : Margin 202 31 435134376806116447189231770631025 :=
  margin_of_many (k:=30) (by decide) (bound31x202 six seven) (by decide +kernel) (by decide +kernel)

theorem loss31x203 (six : SixAt25) (seven : SevenAt29) : Margin 203 31 855340861472222401464384434189335 :=
  margin_of_many (k:=30) (by decide) (bound31x203 six seven) (by decide +kernel) (by decide +kernel)

theorem loss31x204 (six : SixAt25) (seven : SevenAt29) : Margin 204 31 1361536301181578707368376812874437 :=
  margin_of_many (k:=30) (by decide) (bound31x204 six seven) (by decide +kernel) (by decide +kernel)

theorem loss31x205 (six : SixAt25) (seven : SevenAt29) : Margin 205 31 1970590195658120373471276553666235 :=
  margin_of_many (k:=30) (by decide) (bound31x205 six seven) (by decide +kernel) (by decide +kernel)

theorem loss31x206 (six : SixAt25) (seven : SevenAt29) : Margin 206 31 2702540944156484485555988686210153 :=
  margin_of_many (k:=30) (by decide) (bound31x206 six seven) (by decide +kernel) (by decide +kernel)

theorem loss31x207 (six : SixAt25) (seven : SevenAt29) : Margin 207 31 3581165073711043727895376411925571 :=
  margin_of_many (k:=30) (by decide) (bound31x207 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary31 (six : SixAt25) (seven : SevenAt29)
    (hn : 201 ≤ n) : StarResult n 31 := by
  by_cases e201 : n = 201
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss31x201 six seven)
  by_cases e202 : n = 202
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss31x202 six seven)
  by_cases e203 : n = 203
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss31x203 six seven)
  by_cases e204 : n = 204
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss31x204 six seven)
  by_cases e205 : n = 205
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss31x205 six seven)
  by_cases e206 : n = 206
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss31x206 six seven)
  by_cases e207 : n = 207
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss31x207 six seven)
  have hm : 208 ≤ n := by omega
  exact stars_of_mixed (k:=30) (restricted31 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary31
#print axioms Erdos1020.Exterior.restricted31
