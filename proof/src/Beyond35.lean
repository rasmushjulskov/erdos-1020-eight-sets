import Beyond34

/-! Explicit numerical deductions at rank 35. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound35x140 : ManyGap 140 35 203397696465439780483662303646920 :=
  at_boundary (r:=35) (by decide) (by decide +kernel)

theorem bound35x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 35 261147813326594124063827785907733 :=
  advance (k:=32) (by decide) (bound35x140) (bound34x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 35 334341122923356271364385927176667 :=
  advance (k:=32) (by decide) (bound35x141 six seven) (bound34x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 35 426852611256771457677130982445284 :=
  advance (k:=32) (by decide) (bound35x142 six seven) (bound34x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 35 543465481677851875238691058082201 :=
  advance (k:=32) (by decide) (bound35x143 six seven) (bound34x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 35 690068853376901898789586989121856 :=
  advance (k:=32) (by decide) (bound35x144 six seven) (bound34x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 35 873895117352147410773585912032716 :=
  advance (k:=32) (by decide) (bound35x145 six seven) (bound34x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 35 1103804196873997117853535676140343 :=
  advance (k:=32) (by decide) (bound35x146 six seven) (bound34x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 35 1390623143367353154990945048204280 :=
  advance (k:=32) (by decide) (bound35x147 six seven) (bound34x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 35 1747550849371969403662012978468461 :=
  advance (k:=32) (by decide) (bound35x148 six seven) (bound34x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 35 2190639196419638428032681480583144 :=
  advance (k:=32) (by decide) (bound35x149 six seven) (bound34x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 35 2739363697051397882281425517147069 :=
  advance (k:=32) (by decide) (bound35x150 six seven) (bound34x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 35 3417298657581851530338861964521996 :=
  advance (k:=32) (by decide) (bound35x151 six seven) (bound34x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 35 4252914103240777509658141210335207 :=
  advance (k:=32) (by decide) (bound35x152 six seven) (bound34x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 35 5280514192215287458152614352808126 :=
  advance (k:=32) (by decide) (bound35x153 six seven) (bound34x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 35 6541339622359977333829622513169979 :=
  advance (k:=32) (by decide) (bound35x154 six seven) (bound34x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 35 8084859626223531528289727287676197 :=
  advance (k:=32) (by decide) (bound35x155 six seven) (bound34x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 35 9970282578084339594606439409826502 :=
  advance (k:=32) (by decide) (bound35x156 six seven) (bound34x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 35 12268318020973044235571245028259630 :=
  advance (k:=32) (by decide) (bound35x157 six seven) (bound34x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 35 15063227079978015749854014027508520 :=
  advance (k:=32) (by decide) (bound35x158 six seven) (bound34x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 35 18455202774965539068483633198215714 :=
  advance (k:=32) (by decide) (bound35x159 six seven) (bound34x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 35 22563126691140889265285753986634971 :=
  advance (k:=32) (by decide) (bound35x160 six seven) (bound34x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 35 27527753813526707448202237480323041 :=
  advance (k:=32) (by decide) (bound35x161 six seven) (bound34x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 35 33515383077481100651498440789154979 :=
  advance (k:=32) (by decide) (bound35x162 six seven) (bound34x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 35 40722077317993857892087125747372003 :=
  advance (k:=32) (by decide) (bound35x163 six seven) (bound34x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 35 49378502789854545755450672894308416 :=
  advance (k:=32) (by decide) (bound35x164 six seven) (bound34x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 35 59755465238468096469373673137954950 :=
  advance (k:=32) (by decide) (bound35x165 six seven) (bound34x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 35 72170226569005352848650592173049793 :=
  advance (k:=32) (by decide) (bound35x166 six seven) (bound34x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 35 86993693410212758285818737066996934 :=
  advance (k:=32) (by decide) (bound35x167 six seven) (bound34x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 35 104658576193185684946740092396981270 :=
  advance (k:=32) (by decide) (bound35x168 six seven) (bound34x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 35 125668624628126729661220327936733880 :=
  advance (k:=32) (by decide) (bound35x169 six seven) (bound34x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 35 150609052492655216650997504836917620 :=
  advance (k:=32) (by decide) (bound35x170 six seven) (bound34x170 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 35 180158271236187945125613829744439218 :=
  advance (k:=32) (by decide) (bound35x171 six seven) (bound34x171 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 35 215101057804948420529535686565004459 :=
  advance (k:=32) (by decide) (bound35x172 six seven) (bound34x172 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 35 256343286997237441694638069996211133 :=
  advance (k:=32) (by decide) (bound35x173 six seven) (bound34x173 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 35 304928362201460177010063158777225960 :=
  advance (k:=32) (by decide) (bound35x174 six seven) (bound34x174 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 35 362055480107133262689515186403446241 :=
  advance (k:=32) (by decide) (bound35x175 six seven) (bound34x175 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 35 429099864378313421411547888186084874 :=
  advance (k:=32) (by decide) (bound35x176 six seven) (bound34x176 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 35 507635099748618725552635153290105633 :=
  advance (k:=32) (by decide) (bound35x177 six seven) (bound34x177 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x179 (six : SixAt25) (seven : SevenAt29) : ManyGap 179 35 599457690919902794525315913665224036 :=
  advance (k:=32) (by decide) (bound35x178 six seven) (bound34x178 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x180 (six : SixAt25) (seven : SevenAt29) : ManyGap 180 35 706613959281702133007238071030244725 :=
  advance (k:=32) (by decide) (bound35x179 six seven) (bound34x179 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x181 (six : SixAt25) (seven : SevenAt29) : ManyGap 181 35 831429373927694173465810898879244047 :=
  advance (k:=32) (by decide) (bound35x180 six seven) (bound34x180 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x182 (six : SixAt25) (seven : SevenAt29) : ManyGap 182 35 976540390665628402715231210174563860 :=
  advance (k:=32) (by decide) (bound35x181 six seven) (bound34x181 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x183 (six : SixAt25) (seven : SevenAt29) : ManyGap 183 35 1144928842428084496941781432181978092 :=
  advance (k:=32) (by decide) (bound35x182 six seven) (bound34x182 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x184 (six : SixAt25) (seven : SevenAt29) : ManyGap 184 35 1339958885176609601075098910127346854 :=
  advance (k:=32) (by decide) (bound35x183 six seven) (bound34x183 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x185 (six : SixAt25) (seven : SevenAt29) : ManyGap 185 35 1565416453806083180035026689369003719 :=
  advance (k:=32) (by decide) (bound35x184 six seven) (bound34x184 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x186 (six : SixAt25) (seven : SevenAt29) : ManyGap 186 35 1825551122651896678838515763892047517 :=
  advance (k:=32) (by decide) (bound35x185 six seven) (bound34x185 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x187 (six : SixAt25) (seven : SevenAt29) : ManyGap 187 35 2125120192934886929646889895005649934 :=
  advance (k:=32) (by decide) (bound35x186 six seven) (bound34x186 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x188 (six : SixAt25) (seven : SevenAt29) : ManyGap 188 35 2469434742417846171350525945272482541 :=
  advance (k:=32) (by decide) (bound35x187 six seven) (bound34x187 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x189 (six : SixAt25) (seven : SevenAt29) : ManyGap 189 35 2864407267808637388185210071887225865 :=
  advance (k:=32) (by decide) (bound35x188 six seven) (bound34x188 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x190 (six : SixAt25) (seven : SevenAt29) : ManyGap 190 35 3316600424609589943385939922873602324 :=
  advance (k:=32) (by decide) (bound35x189 six seven) (bound34x189 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x191 (six : SixAt25) (seven : SevenAt29) : ManyGap 191 35 3833276218133313911942632519345071282 :=
  advance (k:=32) (by decide) (bound35x190 six seven) (bound34x190 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x192 (six : SixAt25) (seven : SevenAt29) : ManyGap 192 35 4422444819354917163028076237023507401 :=
  advance (k:=32) (by decide) (bound35x191 six seven) (bound34x191 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x193 (six : SixAt25) (seven : SevenAt29) : ManyGap 193 35 5092912009321903951381222601905670442 :=
  advance (k:=32) (by decide) (bound35x192 six seven) (bound34x192 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x194 (six : SixAt25) (seven : SevenAt29) : ManyGap 194 35 5854324052544535683924129370405273726 :=
  advance (k:=32) (by decide) (bound35x193 six seven) (bound34x193 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x195 (six : SixAt25) (seven : SevenAt29) : ManyGap 195 35 6717208556906535659567774449577113089 :=
  advance (k:=32) (by decide) (bound35x194 six seven) (bound34x194 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x196 (six : SixAt25) (seven : SevenAt29) : ManyGap 196 35 7693009587825611058353197169839678707 :=
  advance (k:=32) (by decide) (bound35x195 six seven) (bound34x195 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x197 (six : SixAt25) (seven : SevenAt29) : ManyGap 197 35 8794114959016636333766316758220362755 :=
  advance (k:=32) (by decide) (bound35x196 six seven) (bound34x196 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x198 (six : SixAt25) (seven : SevenAt29) : ManyGap 198 35 10033873211116158627848819353167699647 :=
  advance (k:=32) (by decide) (bound35x197 six seven) (bound34x197 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x199 (six : SixAt25) (seven : SevenAt29) : ManyGap 199 35 11426597300699727921506483831447050307 :=
  advance (k:=32) (by decide) (bound35x198 six seven) (bound34x198 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x200 (six : SixAt25) (seven : SevenAt29) : ManyGap 200 35 12987552048759871781974127769546378564 :=
  advance (k:=32) (by decide) (bound35x199 six seven) (bound34x199 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x201 (six : SixAt25) (seven : SevenAt29) : ManyGap 201 35 14732922069608962907035250851691685814 :=
  advance (k:=32) (by decide) (bound35x200 six seven) (bound34x200 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x202 (six : SixAt25) (seven : SevenAt29) : ManyGap 202 35 16679756268319306352446721295102827781 :=
  advance (k:=32) (by decide) (bound35x201 six seven) (bound34x201 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x203 (six : SixAt25) (seven : SevenAt29) : ManyGap 203 35 18845884245374355116813557178818767183 :=
  advance (k:=32) (by decide) (bound35x202 six seven) (bound34x202 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x204 (six : SixAt25) (seven : SevenAt29) : ManyGap 204 35 21249799060710336916924939189750041093 :=
  advance (k:=32) (by decide) (bound35x203 six seven) (bound34x203 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x205 (six : SixAt25) (seven : SevenAt29) : ManyGap 205 35 23910499761887551203344386085464604154 :=
  advance (k:=32) (by decide) (bound35x204 six seven) (bound34x204 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x206 (six : SixAt25) (seven : SevenAt29) : ManyGap 206 35 26847285844894011896156783174689281016 :=
  advance (k:=32) (by decide) (bound35x205 six seven) (bound34x205 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x207 (six : SixAt25) (seven : SevenAt29) : ManyGap 207 35 30079499667914243447504291890998319938 :=
  advance (k:=32) (by decide) (bound35x206 six seven) (bound34x206 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x208 (six : SixAt25) (seven : SevenAt29) : ManyGap 208 35 33626217372850260008317771206317776590 :=
  advance (k:=32) (by decide) (bound35x207 six seven) (bound34x207 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x209 (six : SixAt25) (seven : SevenAt29) : ManyGap 209 35 37505878458795971166307757466314820155 :=
  advance (k:=32) (by decide) (bound35x208 six seven) (bound34x208 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x210 (six : SixAt25) (seven : SevenAt29) : ManyGap 210 35 41735842347828035267133793422976927251 :=
  advance (k:=32) (by decide) (bound35x209 six seven) (bound34x209 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x211 (six : SixAt25) (seven : SevenAt29) : ManyGap 211 35 46331858164401049059172998800904352653 :=
  advance (k:=32) (by decide) (bound35x210 six seven) (bound34x210 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x212 (six : SixAt25) (seven : SevenAt29) : ManyGap 212 35 51307431462801629075471896936571864625 :=
  advance (k:=32) (by decide) (bound35x211 six seven) (bound34x211 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x213 (six : SixAt25) (seven : SevenAt29) : ManyGap 213 35 56673068721674778815708877498296636082 :=
  advance (k:=32) (by decide) (bound35x212 six seven) (bound34x212 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x214 (six : SixAt25) (seven : SevenAt29) : ManyGap 214 35 62435377010154388013464842681706086042 :=
  advance (k:=32) (by decide) (bound35x213 six seven) (bound34x213 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x215 (six : SixAt25) (seven : SevenAt29) : ManyGap 215 35 68596260205536887670337008804616349638 :=
  advance (k:=32) (by decide) (bound35x214 six seven) (bound34x214 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x216 (six : SixAt25) (seven : SevenAt29) : ManyGap 216 35 75151993913957582464209535797918174938 :=
  advance (k:=32) (by decide) (bound35x215 six seven) (bound34x215 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x217 (six : SixAt25) (seven : SevenAt29) : ManyGap 217 35 82092125893748380635520506933212338527 :=
  advance (k:=32) (by decide) (bound35x216 six seven) (bound34x216 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x218 (six : SixAt25) (seven : SevenAt29) : ManyGap 218 35 89398170454153655404364854915696591787 :=
  advance (k:=32) (by decide) (bound35x217 six seven) (bound34x217 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x219 (six : SixAt25) (seven : SevenAt29) : ManyGap 219 35 97042059853330150906086809374825306759 :=
  advance (k:=32) (by decide) (bound35x218 six seven) (bound34x218 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x220 (six : SixAt25) (seven : SevenAt29) : ManyGap 220 35 104984309371320416612248026168270205143 :=
  advance (k:=32) (by decide) (bound35x219 six seven) (bound34x219 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x221 (six : SixAt25) (seven : SevenAt29) : ManyGap 221 35 113171845344354558116182329543888281238 :=
  advance (k:=32) (by decide) (bound35x220 six seven) (bound34x220 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x222 (six : SixAt25) (seven : SevenAt29) : ManyGap 222 35 121537494939269633012047147513638028867 :=
  advance (k:=32) (by decide) (bound35x221 six seven) (bound34x221 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x223 (six : SixAt25) (seven : SevenAt29) : ManyGap 223 35 130000986057566773605650119366902640233 :=
  advance (k:=32) (by decide) (bound35x222 six seven) (bound34x222 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x224 (six : SixAt25) (seven : SevenAt29) : ManyGap 224 35 138466494028032389098596793621300090875 :=
  advance (k:=32) (by decide) (bound35x223 six seven) (bound34x223 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x225 (six : SixAt25) (seven : SevenAt29) : ManyGap 225 35 146819747531410110363547638656530103680 :=
  advance (k:=32) (by decide) (bound35x224 six seven) (bound34x224 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x226 (six : SixAt25) (seven : SevenAt29) : ManyGap 226 35 154924617884604048932863409823572020443 :=
  advance (k:=32) (by decide) (bound35x225 six seven) (bound34x225 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x227 (six : SixAt25) (seven : SevenAt29) : ManyGap 227 35 162619103315151319164540863820583262391 :=
  advance (k:=32) (by decide) (bound35x226 six seven) (bound34x226 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x228 (six : SixAt25) (seven : SevenAt29) : ManyGap 228 35 169710605393335154370587077173156740911 :=
  advance (k:=32) (by decide) (bound35x227 six seven) (bound34x227 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x229 (six : SixAt25) (seven : SevenAt29) : ManyGap 229 35 175970378064076289848360168132826490336 :=
  advance (k:=32) (by decide) (bound35x228 six seven) (bound34x228 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x230 (six : SixAt25) (seven : SevenAt29) : ManyGap 230 35 181211127655533462351642937377066507023 :=
  advance (k:=32) (by decide) (bound35x229 six seven) (bound34x229 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x231 (six : SixAt25) (seven : SevenAt29) : ManyGap 231 35 185236973710608310402447332261941151703 :=
  advance (k:=32) (by decide) (bound35x230 six seven) (bound34x230 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x232 (six : SixAt25) (seven : SevenAt29) : ManyGap 232 35 187815823468395310135171582104841299694 :=
  advance (k:=32) (by decide) (bound35x231 six seven) (bound34x231 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x233 (six : SixAt25) (seven : SevenAt29) : ManyGap 233 35 188672940355965793040070858945490505609 :=
  advance (k:=32) (by decide) (bound35x232 six seven) (bound34x232 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x234 (six : SixAt25) (seven : SevenAt29) : ManyGap 234 35 187483416353588250571180454256592680776 :=
  advance (k:=32) (by decide) (bound35x233 six seven) (bound34x233 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x235 (six : SixAt25) (seven : SevenAt29) : ManyGap 235 35 183863369188647997776822429452524397979 :=
  advance (k:=32) (by decide) (bound35x234 six seven) (bound34x234 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x236 (six : SixAt25) (seven : SevenAt29) : ManyGap 236 35 177359657321451477857373292771639658850 :=
  improve (k:=32) (by decide) (by decide) (bound35x235 six seven) (bound34x235 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x237 (six : SixAt25) (seven : SevenAt29) : ManyGap 237 35 167643918072783361873920525262593565361 :=
  improve (k:=32) (by decide) (by decide) (bound35x236 six seven) (bound34x236 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x238 (six : SixAt25) (seven : SevenAt29) : ManyGap 238 35 156074574626920766485970442463043925836 :=
  improve (k:=32) (by decide) (by decide) (bound35x237 six seven) (bound34x237 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x239 (six : SixAt25) (seven : SevenAt29) : ManyGap 239 35 142311086474772129507232052886420349271 :=
  improve (k:=32) (by decide) (by decide) (bound35x238 six seven) (range34 six seven 238 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x240 (six : SixAt25) (seven : SevenAt29) : ManyGap 240 35 125952727265168821937113481312490062858 :=
  improve (k:=32) (by decide) (by decide) (bound35x239 six seven) (range34 six seven 239 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x241 (six : SixAt25) (seven : SevenAt29) : ManyGap 241 35 106528363037335396836054231239068273085 :=
  improve (k:=32) (by decide) (by decide) (bound35x240 six seven) (range34 six seven 240 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x242 (six : SixAt25) (seven : SevenAt29) : ManyGap 242 35 83484564119575295632793307537730432272 :=
  improve (k:=32) (by decide) (by decide) (bound35x241 six seven) (range34 six seven 241 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x243 (six : SixAt25) (seven : SevenAt29) : ManyGap 243 35 56171790281078241490145501187317436739 :=
  improve (k:=32) (by decide) (by decide) (bound35x242 six seven) (range34 six seven 242 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x244 (six : SixAt25) (seven : SevenAt29) : ManyGap 244 35 23828349761247351569288830730038914406 :=
  improve (k:=32) (by decide) (by decide) (bound35x243 six seven) (range34 six seven 243 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound35x245 (six : SixAt25) (seven : SevenAt29) : ManyGap 245 35 245 :=
  advance (k:=32) (by decide) (bound35x244 six seven) (range34 six seven 244 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range35 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 245, ManyGap n 35 245 :=
  many_up (k:=32) (by decide) (by decide) (bound35x245 six seven)
    (fun j hj => single34 six seven j (by omega))

theorem ready35 (six : SixAt25) (seven : SevenAt29) (hn : 242 ≤ n) :
    ∃ d, ManyGap n 35 d ∧ d ≤ (n-39).choose 33 := by
  by_cases e242 : n = 242
  · subst n
    exact ⟨_,(bound35x242 six seven),by decide +kernel⟩
  by_cases e243 : n = 243
  · subst n
    exact ⟨_,(bound35x243 six seven),by decide +kernel⟩
  by_cases e244 : n = 244
  · subst n
    exact ⟨_,(bound35x244 six seven),by decide +kernel⟩
  have hm : 245 ≤ n := by omega
  exact ⟨_,range35 six seven n hm,
    Nat.le_trans (by decide +kernel : 245 ≤ Nat.choose 206 33)
      (Nat.choose_le_choose 33 (Nat.sub_le_sub_right hm 39))⟩

theorem single35 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 242, Omit n 35 38 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready35 six seven hn
  exact ceiling_of_many (k:=34) (by omega) le_rfl h c

theorem restricted35 (six : SixAt25) (seven : SevenAt29)
    (hn : 242 ≤ n) : MixedResult n 35 := by
  obtain ⟨d,h,c⟩ := ready35 six seven hn
  exact mixed_of_many (k:=34) (by decide) (by omega) le_rfl h c

theorem loss35x235 (six : SixAt25) (seven : SevenAt29) : Margin 235 35 14443058770464139468048495535391784641 :=
  margin_of_many (k:=34) (by decide) (bound35x235 six seven) (by decide +kernel) (by decide +kernel)

theorem loss35x236 (six : SixAt25) (seven : SevenAt29) : Margin 236 35 61881103512759828251791018168274848870 :=
  margin_of_many (k:=34) (by decide) (bound35x236 six seven) (by decide +kernel) (by decide +kernel)

theorem loss35x237 (six : SixAt25) (seven : SevenAt29) : Margin 237 35 120682447139481643247296463266717194805 :=
  margin_of_many (k:=34) (by decide) (bound35x237 six seven) (by decide +kernel) (by decide +kernel)

theorem loss35x238 (six : SixAt25) (seven : SevenAt29) : Margin 238 35 191053134212066053630751991164751845866 :=
  margin_of_many (k:=34) (by decide) (bound35x238 six seven) (by decide +kernel) (by decide +kernel)

theorem loss35x239 (six : SixAt25) (seven : SevenAt29) : Margin 239 35 275187309436799100992945908639410073729 :=
  margin_of_many (k:=34) (by decide) (bound35x239 six seven) (by decide +kernel) (by decide +kernel)

theorem loss35x240 (six : SixAt25) (seven : SevenAt29) : Margin 240 35 375679843871135455925258397687998588242 :=
  margin_of_many (k:=34) (by decide) (bound35x240 six seven) (by decide +kernel) (by decide +kernel)

theorem loss35x241 (six : SixAt25) (seven : SevenAt29) : Margin 241 35 495596742533305235958630136810008892765 :=
  margin_of_many (k:=34) (by decide) (bound35x241 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary35 (six : SixAt25) (seven : SevenAt29)
    (hn : 235 ≤ n) : StarResult n 35 := by
  by_cases e235 : n = 235
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss35x235 six seven)
  by_cases e236 : n = 236
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss35x236 six seven)
  by_cases e237 : n = 237
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss35x237 six seven)
  by_cases e238 : n = 238
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss35x238 six seven)
  by_cases e239 : n = 239
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss35x239 six seven)
  by_cases e240 : n = 240
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss35x240 six seven)
  by_cases e241 : n = 241
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss35x241 six seven)
  have hm : 242 ≤ n := by omega
  exact stars_of_mixed (k:=34) (restricted35 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary35
#print axioms Erdos1020.Exterior.restricted35
