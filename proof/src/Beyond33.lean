import Beyond32

/-! Explicit numerical deductions at rank 33. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound33x132 : ManyGap 132 33 2327159871861513767679216609620 :=
  at_boundary (r:=33) (by decide) (by decide +kernel)

theorem bound33x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 33 2978975155247501637238819841035 :=
  advance (k:=30) (by decide) (bound33x132) (bound32x132 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 33 3801658397068758604551037361352 :=
  advance (k:=30) (by decide) (bound33x133 six seven) (bound32x133 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 33 4836933257668609454709265346796 :=
  advance (k:=30) (by decide) (bound33x134 six seven) (bound32x134 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 33 6135958492617332954672975041365 :=
  advance (k:=30) (by decide) (bound33x135 six seven) (bound32x135 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 33 7761288482267428136014435761599 :=
  advance (k:=30) (by decide) (bound33x136 six seven) (bound32x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 33 9789203897680848213057201550118 :=
  advance (k:=30) (by decide) (bound33x137 six seven) (bound32x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 33 12312474843018895415331175726594 :=
  advance (k:=30) (by decide) (bound33x138 six seven) (bound32x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 33 15443627864825256431312886616641 :=
  advance (k:=30) (by decide) (bound33x139 six seven) (bound32x139 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 33 19318798312887134386974384856223 :=
  advance (k:=30) (by decide) (bound33x140 six seven) (bound32x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 33 24102260744929545892174785862960 :=
  advance (k:=30) (by decide) (bound33x141 six seven) (bound32x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 33 29991742451439780986008865986626 :=
  advance (k:=30) (by decide) (bound33x142 six seven) (bound32x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 33 37224638791126385589720034476965 :=
  advance (k:=30) (by decide) (bound33x143 six seven) (bound32x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 33 46085263912194643801003154771335 :=
  advance (k:=30) (by decide) (bound33x144 six seven) (bound32x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 33 56913286611903559075500935699406 :=
  advance (k:=30) (by decide) (bound33x145 six seven) (bound32x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 33 70113518554913254343804613486308 :=
  advance (k:=30) (by decide) (bound33x146 six seven) (bound32x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 33 86167240797061197709338572107922 :=
  advance (k:=30) (by decide) (bound33x147 six seven) (bound32x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 33 105645274475025241377833923211992 :=
  advance (k:=30) (by decide) (bound33x148 six seven) (bound32x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 33 129223022507388660714175866797788 :=
  advance (k:=30) (by decide) (bound33x149 six seven) (bound32x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 33 157697731036338049397317137326396 :=
  advance (k:=30) (by decide) (bound33x150 six seven) (bound32x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 33 192008241880752982986713706232476 :=
  advance (k:=30) (by decide) (bound33x151 six seven) (bound32x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 33 233257530147063561305592668706606 :=
  advance (k:=30) (by decide) (bound33x152 six seven) (bound32x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 33 282738343929806264655302717714885 :=
  advance (k:=30) (by decide) (bound33x153 six seven) (bound32x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 33 341962285191637834170850657187591 :=
  advance (k:=30) (by decide) (bound33x154 six seven) (bound32x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 33 412692691787010639806768382784271 :=
  advance (k:=30) (by decide) (bound33x155 six seven) (bound32x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 33 496981699386688955328596759792574 :=
  advance (k:=30) (by decide) (bound33x156 six seven) (bound32x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 33 597211877802109917660180309672948 :=
  advance (k:=30) (by decide) (bound33x157 six seven) (bound32x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 33 716142847723175333398016146636783 :=
  advance (k:=30) (by decide) (bound33x158 six seven) (bound32x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 33 856963289746455904257845821034445 :=
  advance (k:=30) (by decide) (bound33x159 six seven) (bound32x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 33 1023348756061917244054509052738292 :=
  advance (k:=30) (by decide) (bound33x160 six seven) (bound32x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 33 1219525684389940286350414336609062 :=
  advance (k:=30) (by decide) (bound33x161 six seven) (bound32x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 33 1450341991715818389494788732024685 :=
  advance (k:=30) (by decide) (bound33x162 six seven) (bound32x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 33 1721344589646784700605081033336871 :=
  advance (k:=30) (by decide) (bound33x163 six seven) (bound32x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 33 2038864110920475685383951562401884 :=
  advance (k:=30) (by decide) (bound33x164 six seven) (bound32x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 33 2410107064246922023528768027096323 :=
  advance (k:=30) (by decide) (bound33x165 six seven) (bound32x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 33 2843255538102185641732339533670795 :=
  advance (k:=30) (by decide) (bound33x166 six seven) (bound32x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 33 3347574448325103499924930199546834 :=
  advance (k:=30) (by decide) (bound33x167 six seven) (bound32x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 33 3933526166763177334356620350238330 :=
  advance (k:=30) (by decide) (bound33x168 six seven) (bound32x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 33 4612892177089986470635346567987618 :=
  advance (k:=30) (by decide) (bound33x169 six seven) (bound32x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 33 5398901172516611508155845056746363 :=
  advance (k:=30) (by decide) (bound33x170 six seven) (bound32x170 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 33 6306362730396269502529319519817913 :=
  advance (k:=30) (by decide) (bound33x171 six seven) (bound32x171 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 33 7351805361106143436954473827975753 :=
  advance (k:=30) (by decide) (bound33x172 six seven) (bound32x172 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 33 8553617321721786762328697867143454 :=
  advance (k:=30) (by decide) (bound33x173 six seven) (bound32x173 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 33 9932188095405910623299623732137072 :=
  advance (k:=30) (by decide) (bound33x174 six seven) (bound32x174 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 33 11510047899540600429142963815632366 :=
  advance (k:=30) (by decide) (bound33x175 six seven) (bound32x175 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 33 13312002032540122165038260433581004 :=
  advance (k:=30) (by decide) (bound33x176 six seven) (bound32x176 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 33 15365256205957641804389356842129326 :=
  advance (k:=30) (by decide) (bound33x177 six seven) (bound32x177 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x179 (six : SixAt25) (seven : SevenAt29) : ManyGap 179 33 17699528214105934506468466434729033 :=
  advance (k:=30) (by decide) (bound33x178 six seven) (bound32x178 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x180 (six : SixAt25) (seven : SevenAt29) : ManyGap 180 33 20347140343383487707771375111282171 :=
  advance (k:=30) (by decide) (bound33x179 six seven) (bound32x179 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x181 (six : SixAt25) (seven : SevenAt29) : ManyGap 181 33 23343085788908586888453278982115579 :=
  advance (k:=30) (by decide) (bound33x180 six seven) (bound32x180 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x182 (six : SixAt25) (seven : SevenAt29) : ManyGap 182 33 26725060992901112272964602053056570 :=
  advance (k:=30) (by decide) (bound33x181 six seven) (bound32x181 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x183 (six : SixAt25) (seven : SevenAt29) : ManyGap 183 33 30533454769804544238495480631218983 :=
  advance (k:=30) (by decide) (bound33x182 six seven) (bound32x182 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x184 (six : SixAt25) (seven : SevenAt29) : ManyGap 184 33 34811285269971995571719952907489333 :=
  advance (k:=30) (by decide) (bound33x183 six seven) (bound32x183 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x185 (six : SixAt25) (seven : SevenAt29) : ManyGap 185 33 39604074069387456892673777263622459 :=
  advance (k:=30) (by decide) (bound33x184 six seven) (bound32x184 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x186 (six : SixAt25) (seven : SevenAt29) : ManyGap 186 33 44959644577834202716887367455541070 :=
  advance (k:=30) (by decide) (bound33x185 six seven) (bound32x185 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x187 (six : SixAt25) (seven : SevenAt29) : ManyGap 187 33 50927829473338135183714994679539837 :=
  advance (k:=30) (by decide) (bound33x186 six seven) (bound32x186 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x188 (six : SixAt25) (seven : SevenAt29) : ManyGap 188 33 57560068927879842382364536180765455 :=
  advance (k:=30) (by decide) (bound33x187 six seven) (bound32x187 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x189 (six : SixAt25) (seven : SevenAt29) : ManyGap 189 33 64908877908077267188526716685474499 :=
  advance (k:=30) (by decide) (bound33x188 six seven) (bound32x188 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x190 (six : SixAt25) (seven : SevenAt29) : ManyGap 190 33 73027157580964317550879351487765961 :=
  advance (k:=30) (by decide) (bound33x189 six seven) (bound32x189 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x191 (six : SixAt25) (seven : SevenAt29) : ManyGap 191 33 81967365825452693102316441864064522 :=
  advance (k:=30) (by decide) (bound33x190 six seven) (bound32x190 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x192 (six : SixAt25) (seven : SevenAt29) : ManyGap 192 33 91780519344975718097950889954310643 :=
  advance (k:=30) (by decide) (bound33x191 six seven) (bound32x191 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x193 (six : SixAt25) (seven : SevenAt29) : ManyGap 193 33 102514994762062678299951528458555791 :=
  advance (k:=30) (by decide) (bound33x192 six seven) (bound32x192 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x194 (six : SixAt25) (seven : SevenAt29) : ManyGap 194 33 114215090056305527180362424867242895 :=
  advance (k:=30) (by decide) (bound33x193 six seven) (bound32x193 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x195 (six : SixAt25) (seven : SevenAt29) : ManyGap 195 33 126919300631507979423322248306385502 :=
  advance (k:=30) (by decide) (bound33x194 six seven) (bound32x194 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x196 (six : SixAt25) (seven : SevenAt29) : ManyGap 196 33 140658255989751618340181242818484478 :=
  advance (k:=30) (by decide) (bound33x195 six seven) (bound32x195 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x197 (six : SixAt25) (seven : SevenAt29) : ManyGap 197 33 155452253245896552279064270621728849 :=
  advance (k:=30) (by decide) (bound33x196 six seven) (bound32x196 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x198 (six : SixAt25) (seven : SevenAt29) : ManyGap 198 33 171308919166981305240061674344665332 :=
  advance (k:=30) (by decide) (bound33x197 six seven) (bound32x197 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x199 (six : SixAt25) (seven : SevenAt29) : ManyGap 199 33 188220665519641573264852791590532193 :=
  advance (k:=30) (by decide) (bound33x198 six seven) (bound32x198 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x200 (six : SixAt25) (seven : SevenAt29) : ManyGap 200 33 206161655924167293933538707240465341 :=
  advance (k:=30) (by decide) (bound33x199 six seven) (bound32x199 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x201 (six : SixAt25) (seven : SevenAt29) : ManyGap 201 33 225084194707717407190122102968395843 :=
  advance (k:=30) (by decide) (bound33x200 six seven) (bound32x200 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x202 (six : SixAt25) (seven : SevenAt29) : ManyGap 202 33 244914432619249069454492867227596420 :=
  advance (k:=30) (by decide) (bound33x201 six seven) (bound32x201 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x203 (six : SixAt25) (seven : SevenAt29) : ManyGap 203 33 265547266042051860445307917006665039 :=
  advance (k:=30) (by decide) (bound33x202 six seven) (bound32x202 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x204 (six : SixAt25) (seven : SevenAt29) : ManyGap 204 33 286840285106719812484999650179784481 :=
  advance (k:=30) (by decide) (bound33x203 six seven) (bound32x203 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x205 (six : SixAt25) (seven : SevenAt29) : ManyGap 205 33 308611910697469099276375649213494336 :=
  advance (k:=30) (by decide) (bound33x204 six seven) (bound32x204 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x206 (six : SixAt25) (seven : SevenAt29) : ManyGap 206 33 330644463913942049794945666440847342 :=
  advance (k:=30) (by decide) (bound33x205 six seven) (bound32x205 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x207 (six : SixAt25) (seven : SevenAt29) : ManyGap 207 33 352677294386406326385516756139237841 :=
  advance (k:=30) (by decide) (bound33x206 six seven) (bound32x206 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x208 (six : SixAt25) (seven : SevenAt29) : ManyGap 208 33 374398657851029670890279358839680427 :=
  advance (k:=30) (by decide) (bound33x207 six seven) (bound32x207 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x209 (six : SixAt25) (seven : SevenAt29) : ManyGap 209 33 395436125617966880372798079195144986 :=
  advance (k:=30) (by decide) (bound33x208 six seven) (bound32x208 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x210 (six : SixAt25) (seven : SevenAt29) : ManyGap 210 33 415345272551109772496727303544600338 :=
  advance (k:=30) (by decide) (bound33x209 six seven) (bound32x209 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x211 (six : SixAt25) (seven : SevenAt29) : ManyGap 211 33 433596348485614537030710471609796461 :=
  advance (k:=30) (by decide) (bound33x210 six seven) (bound32x210 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x212 (six : SixAt25) (seven : SevenAt29) : ManyGap 212 33 449558589787058458821630266843498427 :=
  advance (k:=30) (by decide) (bound33x211 six seven) (bound32x211 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x213 (six : SixAt25) (seven : SevenAt29) : ManyGap 213 33 462749742411182931873652085393455510 :=
  advance (k:=30) (by decide) (bound33x212 six seven) (bound32x212 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x214 (six : SixAt25) (seven : SevenAt29) : ManyGap 214 33 472627803818107979558507302830643254 :=
  advance (k:=30) (by decide) (bound33x213 six seven) (bound32x213 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x215 (six : SixAt25) (seven : SevenAt29) : ManyGap 215 33 478549106098956038536183837661604609 :=
  advance (k:=30) (by decide) (bound33x214 six seven) (bound32x214 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x216 (six : SixAt25) (seven : SevenAt29) : ManyGap 216 33 479750050509468502537876407202310311 :=
  advance (k:=30) (by decide) (bound33x215 six seven) (bound32x215 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x217 (six : SixAt25) (seven : SevenAt29) : ManyGap 217 33 475325702958428870496044583605863272 :=
  advance (k:=30) (by decide) (bound33x216 six seven) (bound32x216 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x218 (six : SixAt25) (seven : SevenAt29) : ManyGap 218 33 464204735163530169647622953517021756 :=
  advance (k:=30) (by decide) (bound33x217 six seven) (bound32x217 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x219 (six : SixAt25) (seven : SevenAt29) : ManyGap 219 33 445120115517739686614894106750605791 :=
  improve (k:=30) (by decide) (by decide) (bound33x218 six seven) (bound32x218 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x220 (six : SixAt25) (seven : SevenAt29) : ManyGap 220 33 418632946722760273212358830578084038 :=
  improve (k:=30) (by decide) (by decide) (bound33x219 six seven) (bound32x219 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x221 (six : SixAt25) (seven : SevenAt29) : ManyGap 221 33 387010164442747353644342048507835325 :=
  improve (k:=30) (by decide) (by decide) (bound33x220 six seven) (range32 six seven 220 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x222 (six : SixAt25) (seven : SevenAt29) : ManyGap 222 33 349295444304148888220442624368581768 :=
  improve (k:=30) (by decide) (by decide) (bound33x221 six seven) (range32 six seven 221 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x223 (six : SixAt25) (seven : SevenAt29) : ManyGap 223 33 304361627466391145872827210277807363 :=
  improve (k:=30) (by decide) (by decide) (bound33x222 six seven) (range32 six seven 222 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x224 (six : SixAt25) (seven : SevenAt29) : ManyGap 224 33 250881481346858886005097399487177558 :=
  improve (k:=30) (by decide) (by decide) (bound33x223 six seven) (range32 six seven 223 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x225 (six : SixAt25) (seven : SevenAt29) : ManyGap 225 33 187293671841263246217199322526003433 :=
  improve (k:=30) (by decide) (by decide) (bound33x224 six seven) (range32 six seven 224 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x226 (six : SixAt25) (seven : SevenAt29) : ManyGap 226 33 111763197749624457879903735870719188 :=
  improve (k:=30) (by decide) (by decide) (bound33x225 six seven) (range32 six seven 225 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x227 (six : SixAt25) (seven : SevenAt29) : ManyGap 227 33 22135426267594183363215651021212329 :=
  improve (k:=30) (by decide) (by decide) (bound33x226 six seven) (range32 six seven 226 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound33x228 (six : SixAt25) (seven : SevenAt29) : ManyGap 228 33 228 :=
  advance (k:=30) (by decide) (bound33x227 six seven) (range32 six seven 227 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range33 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 228, ManyGap n 33 228 :=
  many_up (k:=30) (by decide) (by decide) (bound33x228 six seven)
    (fun j hj => single32 six seven j (by omega))

theorem ready33 (six : SixAt25) (seven : SevenAt29) (hn : 225 ≤ n) :
    ∃ d, ManyGap n 33 d ∧ d ≤ (n-37).choose 31 := by
  by_cases e225 : n = 225
  · subst n
    exact ⟨_,(bound33x225 six seven),by decide +kernel⟩
  by_cases e226 : n = 226
  · subst n
    exact ⟨_,(bound33x226 six seven),by decide +kernel⟩
  by_cases e227 : n = 227
  · subst n
    exact ⟨_,(bound33x227 six seven),by decide +kernel⟩
  have hm : 228 ≤ n := by omega
  exact ⟨_,range33 six seven n hm,
    Nat.le_trans (by decide +kernel : 228 ≤ Nat.choose 191 31)
      (Nat.choose_le_choose 31 (Nat.sub_le_sub_right hm 37))⟩

theorem single33 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 225, Omit n 33 36 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready33 six seven hn
  exact ceiling_of_many (k:=32) (by omega) le_rfl h c

theorem restricted33 (six : SixAt25) (seven : SevenAt29)
    (hn : 225 ≤ n) : MixedResult n 33 := by
  obtain ⟨d,h,c⟩ := ready33 six seven hn
  exact mixed_of_many (k:=32) (by decide) (by omega) le_rfl h c

theorem loss33x218 (six : SixAt25) (seven : SevenAt29) : Margin 218 33 53400446107280087043984284138108703 :=
  margin_of_many (k:=32) (by decide) (bound33x218 six seven) (by decide +kernel) (by decide +kernel)

theorem loss33x219 (six : SixAt25) (seven : SevenAt29) : Margin 219 33 181663654462046330106730922940712364 :=
  margin_of_many (k:=32) (by decide) (bound33x219 six seven) (by decide +kernel) (by decide +kernel)

theorem loss33x220 (six : SixAt25) (seven : SevenAt29) : Margin 220 33 339491559389876864761092643523458925 :=
  margin_of_many (k:=32) (by decide) (bound33x220 six seven) (by decide +kernel) (by decide +kernel)

theorem loss33x221 (six : SixAt25) (seven : SevenAt29) : Margin 221 33 528942246597720318983471146176454418 :=
  margin_of_many (k:=32) (by decide) (bound33x221 six seven) (by decide +kernel) (by decide +kernel)

theorem loss33x222 (six : SixAt25) (seven : SevenAt29) : Margin 222 33 756107653944162238629749072968703687 :=
  margin_of_many (k:=32) (by decide) (bound33x222 six seven) (by decide +kernel) (by decide +kernel)

theorem loss33x223 (six : SixAt25) (seven : SevenAt29) : Margin 223 33 1028206878128361900623642413851727580 :=
  margin_of_many (k:=32) (by decide) (bound33x223 six seven) (by decide +kernel) (by decide +kernel)

theorem loss33x224 (six : SixAt25) (seven : SevenAt29) : Margin 224 33 1353786248432093822485265565525381497 :=
  margin_of_many (k:=32) (by decide) (bound33x224 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary33 (six : SixAt25) (seven : SevenAt29)
    (hn : 218 ≤ n) : StarResult n 33 := by
  by_cases e218 : n = 218
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss33x218 six seven)
  by_cases e219 : n = 219
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss33x219 six seven)
  by_cases e220 : n = 220
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss33x220 six seven)
  by_cases e221 : n = 221
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss33x221 six seven)
  by_cases e222 : n = 222
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss33x222 six seven)
  by_cases e223 : n = 223
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss33x223 six seven)
  by_cases e224 : n = 224
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss33x224 six seven)
  have hm : 225 ≤ n := by omega
  exact stars_of_mixed (k:=32) (restricted33 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary33
#print axioms Erdos1020.Exterior.restricted33
