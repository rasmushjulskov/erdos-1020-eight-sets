import Beyond33

/-! Explicit numerical deductions at rank 34. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound34x136 : ManyGap 136 34 21752043188755260583901038667824 :=
  at_boundary (r:=34) (by decide) (by decide +kernel)

theorem bound34x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 34 27887941587230612471411240927029 :=
  advance (k:=31) (by decide) (bound34x136) (bound33x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 34 35649143184221858616340503866796 :=
  advance (k:=31) (by decide) (bound34x137 six seven) (bound33x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 34 45438222012584756744084261442194 :=
  advance (k:=31) (by decide) (bound34x138 six seven) (bound33x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 34 57750517592250256566584078556708 :=
  advance (k:=31) (by decide) (bound34x139 six seven) (bound33x139 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 34 73193889591211455879808096176909 :=
  advance (k:=31) (by decide) (bound34x140 six seven) (bound33x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 34 92512324193728552010083879173032 :=
  advance (k:=31) (by decide) (bound34x141 six seven) (bound33x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 34 116614069991763821515597501401432 :=
  advance (k:=31) (by decide) (bound34x142 six seven) (bound33x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 34 146605086216627703891594520438730 :=
  advance (k:=31) (by decide) (bound34x143 six seven) (bound33x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 34 183828704719399090934709359259263 :=
  advance (k:=31) (by decide) (bound34x144 six seven) (bound33x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 34 229912540554358284577265396112462 :=
  advance (k:=31) (by decide) (bound34x145 six seven) (bound33x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 34 286823835603100064793172121986908 :=
  advance (k:=31) (by decide) (bound34x146 six seven) (bound33x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 34 356934586677522055186424890012112 :=
  advance (k:=31) (by decide) (bound34x147 six seven) (bound33x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 34 443097995201066094836577307323718 :=
  advance (k:=31) (by decide) (bound34x148 six seven) (bound33x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 34 548737981058673682773838996569276 :=
  advance (k:=31) (by decide) (bound34x149 six seven) (bound33x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 34 677953729574785530023103641346712 :=
  advance (k:=31) (by decide) (bound34x150 six seven) (bound33x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 34 835641488694534674749857661805348 :=
  advance (k:=31) (by decide) (bound34x151 six seven) (bound33x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 34 1027636103926707548595614675332816 :=
  advance (k:=31) (by decide) (bound34x152 six seven) (bound33x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 34 1260875071745467584919106385926758 :=
  advance (k:=31) (by decide) (bound34x153 six seven) (bound33x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 34 1543588207792635428684303958183787 :=
  advance (k:=31) (by decide) (bound34x154 six seven) (bound33x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 34 1885516363672527721431016451285730 :=
  advance (k:=31) (by decide) (bound34x155 six seven) (bound33x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 34 2298162984012169837503248111654201 :=
  advance (k:=31) (by decide) (bound34x156 six seven) (bound33x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 34 2795082671575805234555748214885763 :=
  advance (k:=31) (by decide) (bound34x157 six seven) (bound33x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 34 3392211319381410597178695042905079 :=
  advance (k:=31) (by decide) (bound34x158 six seven) (bound33x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 34 4108242770565742030388430142270774 :=
  advance (k:=31) (by decide) (bound34x159 six seven) (bound33x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 34 4965057373315053916691073894810675 :=
  advance (k:=31) (by decide) (bound34x160 six seven) (bound33x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 34 5988208201880772955025995778449087 :=
  advance (k:=31) (by decide) (bound34x161 six seven) (bound33x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 34 7207471105935335198038064596934053 :=
  advance (k:=31) (by decide) (bound34x162 six seven) (bound33x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 34 8657465117618643864151272303777538 :=
  advance (k:=31) (by decide) (bound34x163 six seven) (bound33x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 34 10378350074404016438092306425668859 :=
  advance (k:=31) (by decide) (bound34x164 six seven) (bound33x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 34 12416608589189134230110272128562718 :=
  advance (k:=31) (by decide) (bound34x165 six seven) (bound33x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 34 14825919695994641181367483846923041 :=
  advance (k:=31) (by decide) (bound34x166 six seven) (bound33x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 34 17668131595201577477392250591696236 :=
  advance (k:=31) (by decide) (bound34x167 six seven) (bound33x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 34 21014340886064944876658703590362110 :=
  advance (k:=31) (by decide) (bound34x168 six seven) (bound33x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 34 24946085473114123252614122151674200 :=
  advance (k:=31) (by decide) (bound34x169 six seven) (bound33x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 34 29556657931832363695854471947938298 :=
  advance (k:=31) (by decide) (bound34x170 six seven) (bound33x170 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 34 34952545475431856652555000632705461 :=
  advance (k:=31) (by decide) (bound34x171 six seven) (bound33x171 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 34 41255001727877520965190843615326094 :=
  advance (k:=31) (by decide) (bound34x172 six seven) (bound33x172 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 34 48601754217761840305407025502331527 :=
  advance (k:=31) (by decide) (bound34x173 six seven) (bound33x173 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 34 57148849790434014766172256288507301 :=
  advance (k:=31) (by decide) (bound34x174 six seven) (bound33x174 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 34 67072637904990700110316397525893333 :=
  advance (k:=31) (by decide) (bound34x175 six seven) (bound33x175 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 34 78571888984965070808526443342026499 :=
  advance (k:=31) (by decide) (bound34x176 six seven) (bound33x176 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 34 91870041605510065371052856612623343 :=
  advance (k:=31) (by decide) (bound34x177 six seven) (bound33x177 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x179 (six : SixAt25) (seven : SevenAt29) : ManyGap 179 34 107217568208020462482806100765509789 :=
  advance (k:=31) (by decide) (bound34x178 six seven) (bound33x178 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x180 (six : SixAt25) (seven : SevenAt29) : ManyGap 180 34 124894444095660409152092883938731302 :=
  advance (k:=31) (by decide) (bound34x179 six seven) (bound33x179 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x181 (six : SixAt25) (seven : SevenAt29) : ManyGap 181 34 145212698514068585780122050646559313 :=
  advance (k:=31) (by decide) (bound34x180 six seven) (bound33x180 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x182 (six : SixAt25) (seven : SevenAt29) : ManyGap 182 34 168519019463565761836994169762107892 :=
  advance (k:=31) (by decide) (bound34x181 six seven) (bound33x181 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x183 (six : SixAt25) (seven : SevenAt29) : ManyGap 183 34 195197375289046182575342585566629422 :=
  advance (k:=31) (by decide) (bound34x182 six seven) (bound33x182 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x184 (six : SixAt25) (seven : SevenAt29) : ManyGap 184 34 225671606337415348936569073111452565 :=
  advance (k:=31) (by decide) (bound34x183 six seven) (bound33x183 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x185 (six : SixAt25) (seven : SevenAt29) : ManyGap 185 34 260407930275190646657399361479235338 :=
  advance (k:=31) (by decide) (bound34x184 six seven) (bound33x184 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x186 (six : SixAt25) (seven : SevenAt29) : ManyGap 186 34 299917293044564096513174082609500517 :=
  advance (k:=31) (by decide) (bound34x185 six seven) (bound33x185 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x187 (six : SixAt25) (seven : SevenAt29) : ManyGap 187 34 344757483544547094445335057896087987 :=
  advance (k:=31) (by decide) (bound34x186 six seven) (bound33x186 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x188 (six : SixAt25) (seven : SevenAt29) : ManyGap 188 34 395534913530230274361109526412952304 :=
  advance (k:=31) (by decide) (bound34x187 six seven) (bound33x187 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x189 (six : SixAt25) (seven : SevenAt29) : ManyGap 189 34 452905944428046567995095776947260959 :=
  advance (k:=31) (by decide) (bound34x188 six seven) (bound33x188 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x190 (six : SixAt25) (seven : SevenAt29) : ManyGap 190 34 517577619180881530099436808078810258 :=
  advance (k:=31) (by decide) (bound34x189 six seven) (bound33x189 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x191 (six : SixAt25) (seven : SevenAt29) : ManyGap 191 34 590307630034003117712373614839702619 :=
  advance (k:=31) (by decide) (bound34x190 six seven) (bound33x190 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x192 (six : SixAt25) (seven : SevenAt29) : ManyGap 192 34 671903365507229384918018806770303141 :=
  advance (k:=31) (by decide) (bound34x191 six seven) (bound33x191 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x193 (six : SixAt25) (seven : SevenAt29) : ManyGap 193 34 763219849115100755004450460321207384 :=
  advance (k:=31) (by decide) (bound34x192 six seven) (bound33x192 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x194 (six : SixAt25) (seven : SevenAt29) : ManyGap 194 34 865156345991573346116708007396849863 :=
  advance (k:=31) (by decide) (bound34x193 six seven) (bound33x193 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x195 (six : SixAt25) (seven : SevenAt29) : ManyGap 195 34 978651370434238856446179629870489430 :=
  advance (k:=31) (by decide) (bound34x194 six seven) (bound33x194 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x196 (six : SixAt25) (seven : SevenAt29) : ManyGap 196 34 1104675776319828749924767300382211188 :=
  advance (k:=31) (by decide) (bound34x195 six seven) (bound33x195 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x197 (six : SixAt25) (seven : SevenAt29) : ManyGap 197 34 1244223551974243854538884884743527776 :=
  advance (k:=31) (by decide) (bound34x196 six seven) (bound33x196 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x198 (six : SixAt25) (seven : SevenAt29) : ManyGap 198 34 1398299869793627367840110426532709434 :=
  advance (k:=31) (by decide) (bound34x197 six seven) (bound33x197 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x199 (six : SixAt25) (seven : SevenAt29) : ManyGap 199 34 1567906463696714973627928615185234222 :=
  advance (k:=31) (by decide) (bound34x198 six seven) (bound33x198 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x200 (six : SixAt25) (seven : SevenAt29) : ManyGap 200 34 1754024061749555937673651244923353759 :=
  advance (k:=31) (by decide) (bound34x199 six seven) (bound33x199 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x201 (six : SixAt25) (seven : SevenAt29) : ManyGap 201 34 1957591307077608867243128768041601132 :=
  advance (k:=31) (by decide) (bound34x200 six seven) (bound33x200 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x202 (six : SixAt25) (seven : SevenAt29) : ManyGap 202 34 2179479496018428550562555392468616535 :=
  advance (k:=31) (by decide) (bound34x201 six seven) (bound33x201 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x203 (six : SixAt25) (seven : SevenAt29) : ManyGap 203 34 2420462340066259310177796998225331483 :=
  advance (k:=31) (by decide) (bound34x202 six seven) (bound33x202 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x204 (six : SixAt25) (seven : SevenAt29) : ManyGap 204 34 2681179814478910106325113144479502106 :=
  advance (k:=31) (by decide) (bound34x203 six seven) (bound33x203 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x205 (six : SixAt25) (seven : SevenAt29) : ManyGap 205 34 2962094987937557577016055108742110323 :=
  advance (k:=31) (by decide) (bound34x204 six seven) (bound33x204 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x206 (six : SixAt25) (seven : SevenAt29) : ManyGap 206 34 3263447839599400777345224421743648647 :=
  advance (k:=31) (by decide) (bound34x205 six seven) (bound33x205 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x207 (six : SixAt25) (seven : SevenAt29) : ManyGap 207 34 3585210780550811685758401356966022389 :=
  advance (k:=31) (by decide) (bound34x206 six seven) (bound33x206 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x208 (six : SixAt25) (seven : SevenAt29) : ManyGap 208 34 3927035684523037424316677032862082902 :=
  advance (k:=31) (by decide) (bound34x207 six seven) (bound33x207 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x209 (six : SixAt25) (seven : SevenAt29) : ManyGap 209 34 4288190878023570954979967809770323761 :=
  advance (k:=31) (by decide) (bound34x208 six seven) (bound33x208 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x210 (six : SixAt25) (seven : SevenAt29) : ManyGap 210 34 4667486269915016786420125812967081635 :=
  advance (k:=31) (by decide) (bound34x209 six seven) (bound33x209 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x211 (six : SixAt25) (seven : SevenAt29) : ManyGap 211 34 5063184485469104059612458646705555317 :=
  advance (k:=31) (by decide) (bound34x210 six seven) (bound33x210 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x212 (six : SixAt25) (seven : SevenAt29) : ManyGap 212 34 5472895502938696282854935542568941458 :=
  advance (k:=31) (by decide) (bound34x211 six seven) (bound33x211 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x213 (six : SixAt25) (seven : SevenAt29) : ManyGap 213 34 5893451863561178054162153740000030281 :=
  advance (k:=31) (by decide) (bound34x212 six seven) (bound33x212 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x214 (six : SixAt25) (seven : SevenAt29) : ManyGap 214 34 6321028999628645200792766748913253521 :=
  advance (k:=31) (by decide) (bound34x213 six seven) (bound33x213 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x215 (six : SixAt25) (seven : SevenAt29) : ManyGap 215 34 6751052119010556123036166695785047495 :=
  advance (k:=31) (by decide) (bound34x214 six seven) (bound33x214 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x216 (six : SixAt25) (seven : SevenAt29) : ManyGap 216 34 7178055074816856557789718193736235064 :=
  advance (k:=31) (by decide) (bound34x215 six seven) (bound33x215 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x217 (six : SixAt25) (seven : SevenAt29) : ManyGap 217 34 7595513805723988759105727380636741775 :=
  advance (k:=31) (by decide) (bound34x216 six seven) (bound33x216 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x218 (six : SixAt25) (seven : SevenAt29) : ManyGap 218 34 7995649964097545793205201077583007087 :=
  advance (k:=31) (by decide) (bound34x217 six seven) (bound33x217 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x219 (six : SixAt25) (seven : SevenAt29) : ManyGap 219 34 8369199627496187834041034298558788459 :=
  advance (k:=31) (by decide) (bound34x218 six seven) (bound33x218 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x220 (six : SixAt25) (seven : SevenAt29) : ManyGap 220 34 8705141154304951760625910613273206554 :=
  advance (k:=31) (by decide) (bound34x219 six seven) (bound33x219 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x221 (six : SixAt25) (seven : SevenAt29) : ManyGap 221 34 8992433364894860912586442999441065784 :=
  advance (k:=31) (by decide) (bound34x220 six seven) (bound33x220 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x222 (six : SixAt25) (seven : SevenAt29) : ManyGap 222 34 9221615624409777731576423327366154329 :=
  advance (k:=31) (by decide) (bound34x221 six seven) (bound33x221 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x223 (six : SixAt25) (seven : SevenAt29) : ManyGap 223 34 9381460381506083165574487449081740385 :=
  advance (k:=31) (by decide) (bound34x222 six seven) (bound33x222 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x224 (six : SixAt25) (seven : SevenAt29) : ManyGap 224 34 9458656601626032391801036732567298260 :=
  advance (k:=31) (by decide) (bound34x223 six seven) (bound33x223 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x225 (six : SixAt25) (seven : SevenAt29) : ManyGap 225 34 9437438858788691615812240791171451706 :=
  advance (k:=31) (by decide) (bound34x224 six seven) (bound33x224 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x226 (six : SixAt25) (seven : SevenAt29) : ManyGap 226 34 9299153160326222940167816962023801003 :=
  advance (k:=31) (by decide) (bound34x225 six seven) (bound33x225 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x227 (six : SixAt25) (seven : SevenAt29) : ManyGap 227 34 9021749178266519836398199469259691711 :=
  advance (k:=31) (by decide) (bound34x226 six seven) (bound33x226 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x228 (six : SixAt25) (seven : SevenAt29) : ManyGap 228 34 8579186950633147669774598304990791096 :=
  improve (k:=31) (by decide) (by decide) (bound34x227 six seven) (bound33x227 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x229 (six : SixAt25) (seven : SevenAt29) : ManyGap 229 34 8024861525250151045271093404851171302 :=
  improve (k:=31) (by decide) (by decide) (bound34x228 six seven) (bound33x228 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x230 (six : SixAt25) (seven : SevenAt29) : ManyGap 230 34 7364283414250823217296223945625419317 :=
  improve (k:=31) (by decide) (by decide) (bound34x229 six seven) (range33 six seven 229 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x231 (six : SixAt25) (seven : SevenAt29) : ManyGap 231 34 6577865227962302727190948362876674841 :=
  improve (k:=31) (by decide) (by decide) (bound34x230 six seven) (range33 six seven 230 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x232 (six : SixAt25) (seven : SevenAt29) : ManyGap 232 34 5642550544034306389471250943374477469 :=
  improve (k:=31) (by decide) (by decide) (bound34x231 six seven) (range33 six seven 231 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x233 (six : SixAt25) (seven : SevenAt29) : ManyGap 233 34 4531224338014277353401266833329644321 :=
  improve (k:=31) (by decide) (by decide) (bound34x232 six seven) (range33 six seven 232 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x234 (six : SixAt25) (seven : SevenAt29) : ManyGap 234 34 3212027381471596064003630828204019733 :=
  improve (k:=31) (by decide) (by decide) (bound34x233 six seven) (range33 six seven 233 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x235 (six : SixAt25) (seven : SevenAt29) : ManyGap 235 34 1647559635758010228310154956513188217 :=
  improve (k:=31) (by decide) (by decide) (bound34x234 six seven) (range33 six seven 234 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x236 (six : SixAt25) (seven : SevenAt29) : ManyGap 236 34 42665601 :=
  improve (k:=31) (by decide) (by decide) (bound34x235 six seven) (range33 six seven 235 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound34x237 (six : SixAt25) (seven : SevenAt29) : ManyGap 237 34 237 :=
  advance (k:=31) (by decide) (bound34x236 six seven) (range33 six seven 236 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range34 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 237, ManyGap n 34 237 :=
  many_up (k:=31) (by decide) (by decide) (bound34x237 six seven)
    (fun j hj => single33 six seven j (by omega))

theorem ready34 (six : SixAt25) (seven : SevenAt29) (hn : 233 ≤ n) :
    ∃ d, ManyGap n 34 d ∧ d ≤ (n-38).choose 32 := by
  by_cases e233 : n = 233
  · subst n
    exact ⟨_,(bound34x233 six seven),by decide +kernel⟩
  by_cases e234 : n = 234
  · subst n
    exact ⟨_,(bound34x234 six seven),by decide +kernel⟩
  by_cases e235 : n = 235
  · subst n
    exact ⟨_,(bound34x235 six seven),by decide +kernel⟩
  by_cases e236 : n = 236
  · subst n
    exact ⟨_,(bound34x236 six seven),by decide +kernel⟩
  have hm : 237 ≤ n := by omega
  exact ⟨_,range34 six seven n hm,
    Nat.le_trans (by decide +kernel : 237 ≤ Nat.choose 199 32)
      (Nat.choose_le_choose 32 (Nat.sub_le_sub_right hm 38))⟩

theorem single34 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 233, Omit n 34 37 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready34 six seven hn
  exact ceiling_of_many (k:=33) (by omega) le_rfl h c

theorem restricted34 (six : SixAt25) (seven : SevenAt29)
    (hn : 233 ≤ n) : MixedResult n 34 := by
  obtain ⟨d,h,c⟩ := ready34 six seven hn
  exact mixed_of_many (k:=33) (by decide) (by omega) le_rfl h c

theorem loss34x227 (six : SixAt25) (seven : SevenAt29) : Margin 227 34 2133348110528887967721526138854092378 :=
  margin_of_many (k:=33) (by decide) (bound34x227 six seven) (by decide +kernel) (by decide +kernel)

theorem loss34x228 (six : SixAt25) (seven : SevenAt29) : Margin 228 34 4895324618054272326346634648444034664 :=
  margin_of_many (k:=33) (by decide) (bound34x228 six seven) (by decide +kernel) (by decide +kernel)

theorem loss34x229 (six : SixAt25) (seven : SevenAt29) : Margin 229 34 8233761977230247492838463709194809073 :=
  margin_of_many (k:=33) (by decide) (bound34x229 six seven) (by decide +kernel) (by decide +kernel)

theorem loss34x230 (six : SixAt25) (seven : SevenAt29) : Margin 230 34 12232777447405550487305162229171335695 :=
  margin_of_many (k:=33) (by decide) (bound34x230 six seven) (by decide +kernel) (by decide +kernel)

theorem loss34x231 (six : SixAt25) (seven : SevenAt29) : Margin 231 34 17018211103869373971877136331896607021 :=
  margin_of_many (k:=33) (by decide) (bound34x231 six seven) (by decide +kernel) (by decide +kernel)

theorem loss34x232 (six : SixAt25) (seven : SevenAt29) : Margin 232 34 22738959444261193794168807854124075947 :=
  margin_of_many (k:=33) (by decide) (bound34x232 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary34 (six : SixAt25) (seven : SevenAt29)
    (hn : 227 ≤ n) : StarResult n 34 := by
  by_cases e227 : n = 227
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss34x227 six seven)
  by_cases e228 : n = 228
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss34x228 six seven)
  by_cases e229 : n = 229
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss34x229 six seven)
  by_cases e230 : n = 230
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss34x230 six seven)
  by_cases e231 : n = 231
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss34x231 six seven)
  by_cases e232 : n = 232
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss34x232 six seven)
  have hm : 233 ≤ n := by omega
  exact stars_of_mixed (k:=33) (restricted34 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary34
#print axioms Erdos1020.Exterior.restricted34
