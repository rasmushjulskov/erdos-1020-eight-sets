import Beyond31

/-! Explicit numerical deductions at rank 32. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound32x128 : ManyGap 128 32 249077655549758792802577750526 :=
  at_boundary (r:=32) (by decide) (by decide +kernel)

theorem bound32x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 32 318303062904410787741369298714 :=
  advance (k:=29) (by decide) (bound32x128) (bound31x128 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 32 405468699521899149328249314996 :=
  advance (k:=29) (by decide) (bound32x129 six seven) (bound31x129 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x131 (six : SixAt25) (seven : SevenAt29) : ManyGap 131 32 514886756818193559410166984732 :=
  advance (k:=29) (by decide) (bound32x130 six seven) (bound31x130 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x132 (six : SixAt25) (seven : SevenAt29) : ManyGap 132 32 651824297762584715177240923292 :=
  advance (k:=29) (by decide) (bound32x131 six seven) (bound31x131 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 32 822696260451850279533283469069 :=
  advance (k:=29) (by decide) (bound32x132 six seven) (bound31x132 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 32 1035293577519425487089301957156 :=
  advance (k:=29) (by decide) (bound32x133 six seven) (bound31x133 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 32 1299052026082924423886109734241 :=
  advance (k:=29) (by decide) (bound32x134 six seven) (bound31x134 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 32 1625368173691863275569731873122 :=
  advance (k:=29) (by decide) (bound32x135 six seven) (bound31x135 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 32 2027969609448865584560680425879 :=
  advance (k:=29) (by decide) (bound32x136 six seven) (bound31x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 32 2523347547848708727531484560836 :=
  advance (k:=29) (by decide) (bound32x137 six seven) (bound31x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 32 3131260866312342154591443753707 :=
  advance (k:=29) (by decide) (bound32x138 six seven) (bound31x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 32 3875321684586116085624060014042 :=
  advance (k:=29) (by decide) (bound32x139 six seven) (bound31x139 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 32 4783673711724033728551084321505 :=
  advance (k:=29) (by decide) (bound32x140 six seven) (bound31x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 32 5889775768289335030427428830770 :=
  advance (k:=29) (by decide) (bound32x141 six seven) (bound31x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 32 7233304128567056215553090752043 :=
  advance (k:=29) (by decide) (bound32x142 six seven) (bound31x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 32 8861188606994586912430212201194 :=
  advance (k:=29) (by decide) (bound32x143 six seven) (bound31x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 32 10828798617038400365455416564215 :=
  advance (k:=29) (by decide) (bound32x144 six seven) (bound31x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 32 13201296736035589376937987122114 :=
  advance (k:=29) (by decide) (bound32x145 six seven) (bound31x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 32 16055178586048438746920037791732 :=
  advance (k:=29) (by decide) (bound32x146 six seven) (bound31x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 32 19480019051823203692834339157988 :=
  advance (k:=29) (by decide) (bound32x147 six seven) (bound31x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 32 23580445957675510541993838433204 :=
  advance (k:=29) (by decide) (bound32x148 six seven) (bound31x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 32 28478363260940593153534846365856 :=
  advance (k:=29) (by decide) (bound32x149 six seven) (bound31x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 32 34315446524138349430540834313736 :=
  advance (k:=29) (by decide) (bound32x150 six seven) (bound31x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 32 41255933820645474226883149819322 :=
  advance (k:=29) (by decide) (bound32x151 six seven) (bound31x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 32 49489735211849823883743067636071 :=
  advance (k:=29) (by decide) (bound32x152 six seven) (bound31x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 32 59235883397454551825946497802858 :=
  advance (k:=29) (by decide) (bound32x153 six seven) (bound31x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 32 70746346971057840177477659741892 :=
  advance (k:=29) (by decide) (bound32x154 six seven) (bound31x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 32 84310225773129312282965202100923 :=
  advance (k:=29) (by decide) (bound32x155 six seven) (bound31x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 32 100258344957760307482631115497830 :=
  advance (k:=29) (by decide) (bound32x156 six seven) (bound31x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 32 118968260379365533504756858187291 :=
  advance (k:=29) (by decide) (bound32x157 six seven) (bound31x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 32 140869682522334758624214775002998 :=
  advance (k:=29) (by decide) (bound32x158 six seven) (bound31x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 32 166450319154641177415421580728063 :=
  advance (k:=29) (by decide) (bound32x159 six seven) (bound31x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 32 196262128025154722339140790927874 :=
  advance (k:=29) (by decide) (bound32x160 six seven) (bound31x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 32 230927960154780506426840281679973 :=
  advance (k:=29) (by decide) (bound32x161 six seven) (bound31x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 32 271148561204912077812231249374661 :=
  advance (k:=29) (by decide) (bound32x162 six seven) (bound31x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 32 317709882579748163684440978292988 :=
  advance (k:=29) (by decide) (bound32x163 six seven) (bound31x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 32 371490634780280611580832944856039 :=
  advance (k:=29) (by decide) (bound32x164 six seven) (bound31x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 32 433469992421750373154475918557832 :=
  advance (k:=29) (by decide) (bound32x165 six seven) (bound31x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 32 504735332475180715935315253921319 :=
  advance (k:=29) (by decide) (bound32x166 six seven) (bound31x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 32 586489857095820903425485133488776 :=
  advance (k:=29) (by decide) (bound32x167 six seven) (bound31x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 32 680059920872181660339045818004968 :=
  advance (k:=29) (by decide) (bound32x168 six seven) (bound31x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 32 786901844460111675958658653976825 :=
  advance (k:=29) (by decide) (bound32x169 six seven) (bound31x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 32 908607951150876901218289866844590 :=
  advance (k:=29) (by decide) (bound32x170 six seven) (bound31x170 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 32 1046911508537662139250329448155200 :=
  advance (k:=29) (by decide) (bound32x171 six seven) (bound31x171 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 32 1203690192415256302966239452951061 :=
  advance (k:=29) (by decide) (bound32x172 six seven) (bound31x172 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 32 1380967612401128312748361369741778 :=
  advance (k:=29) (by decide) (bound32x173 six seven) (bound31x173 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 32 1580912396563587677422269246980254 :=
  advance (k:=29) (by decide) (bound32x174 six seven) (bound31x174 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 32 1805834324451638826019562144207358 :=
  advance (k:=29) (by decide) (bound32x175 six seven) (bound31x175 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 32 2058176896436262783896666980812962 :=
  advance (k:=29) (by decide) (bound32x176 six seven) (bound31x176 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 32 2340505606657615944639634734546347 :=
  advance (k:=29) (by decide) (bound32x177 six seven) (bound31x177 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x179 (six : SixAt25) (seven : SevenAt29) : ManyGap 179 32 2655491043713652953141860139665978 :=
  advance (k:=29) (by decide) (bound32x178 six seven) (bound31x178 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x180 (six : SixAt25) (seven : SevenAt29) : ManyGap 180 32 3005885773534379883716930252801448 :=
  advance (k:=29) (by decide) (bound32x179 six seven) (bound31x179 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x181 (six : SixAt25) (seven : SevenAt29) : ManyGap 181 32 3394493758007211727164129908801791 :=
  advance (k:=29) (by decide) (bound32x180 six seven) (bound31x180 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x182 (six : SixAt25) (seven : SevenAt29) : ManyGap 182 32 3824131387664751939151550031473133 :=
  advance (k:=29) (by decide) (bound32x181 six seven) (bound31x181 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x183 (six : SixAt25) (seven : SevenAt29) : ManyGap 183 32 4297580467984760519233863869921070 :=
  advance (k:=29) (by decide) (bound32x182 six seven) (bound31x182 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x184 (six : SixAt25) (seven : SevenAt29) : ManyGap 184 32 4817531577252659068781160391729446 :=
  advance (k:=29) (by decide) (bound32x183 six seven) (bound31x183 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x185 (six : SixAt25) (seven : SevenAt29) : ManyGap 185 32 5386515918250496307427724185640531 :=
  advance (k:=29) (by decide) (bound32x184 six seven) (bound31x184 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x186 (six : SixAt25) (seven : SevenAt29) : ManyGap 186 32 6006823437912525947265386707780047 :=
  advance (k:=29) (by decide) (bound32x185 six seven) (bound31x185 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x187 (six : SixAt25) (seven : SevenAt29) : ManyGap 187 32 6680404579720463534456941408694018 :=
  advance (k:=29) (by decide) (bound32x186 six seven) (bound31x186 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x188 (six : SixAt25) (seven : SevenAt29) : ManyGap 188 32 7408752552797849659919039677657444 :=
  advance (k:=29) (by decide) (bound32x187 six seven) (bound31x187 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x189 (six : SixAt25) (seven : SevenAt29) : ManyGap 189 32 8192763297270746321081340008881862 :=
  advance (k:=29) (by decide) (bound32x188 six seven) (bound31x188 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x190 (six : SixAt25) (seven : SevenAt29) : ManyGap 190 32 9032613629366297666285076846240961 :=
  advance (k:=29) (by decide) (bound32x189 six seven) (bound31x189 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x191 (six : SixAt25) (seven : SevenAt29) : ManyGap 191 32 9927615668008764171809193069753033 :=
  advance (k:=29) (by decide) (bound32x190 six seven) (bound31x190 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x192 (six : SixAt25) (seven : SevenAt29) : ManyGap 192 32 10876043145136889865197459514935164 :=
  advance (k:=29) (by decide) (bound32x191 six seven) (bound31x191 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x193 (six : SixAt25) (seven : SevenAt29) : ManyGap 193 32 11874924426520917974254671809747520 :=
  advance (k:=29) (by decide) (bound32x192 six seven) (bound31x192 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x194 (six : SixAt25) (seven : SevenAt29) : ManyGap 194 32 12919796164620880024288904101646753 :=
  advance (k:=29) (by decide) (bound32x193 six seven) (bound31x193 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x195 (six : SixAt25) (seven : SevenAt29) : ManyGap 195 32 14004410449420164168634064887478277 :=
  advance (k:=29) (by decide) (bound32x194 six seven) (bound31x194 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x196 (six : SixAt25) (seven : SevenAt29) : ManyGap 196 32 15120387093525594413287784662837724 :=
  advance (k:=29) (by decide) (bound32x195 six seven) (bound31x195 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x197 (six : SixAt25) (seven : SevenAt29) : ManyGap 197 32 16257408123991662727884079883208595 :=
  advance (k:=29) (by decide) (bound32x196 six seven) (bound31x196 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x198 (six : SixAt25) (seven : SevenAt29) : ManyGap 198 32 17403089481974023169722139515672173 :=
  advance (k:=29) (by decide) (bound32x197 six seven) (bound31x197 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x199 (six : SixAt25) (seven : SevenAt29) : ManyGap 199 32 18542585575309080175320210069095620 :=
  advance (k:=29) (by decide) (bound32x198 six seven) (bound31x198 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x200 (six : SixAt25) (seven : SevenAt29) : ManyGap 200 32 19658121588070699225139178657431534 :=
  advance (k:=29) (by decide) (bound32x199 six seven) (bound31x199 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x201 (six : SixAt25) (seven : SevenAt29) : ManyGap 201 32 20728440969514416723111273540813521 :=
  advance (k:=29) (by decide) (bound32x200 six seven) (bound31x200 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x202 (six : SixAt25) (seven : SevenAt29) : ManyGap 202 32 21728153441474068486880964943750467 :=
  advance (k:=29) (by decide) (bound32x201 six seven) (bound31x201 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x203 (six : SixAt25) (seven : SevenAt29) : ManyGap 203 32 22626966452221509192840383467899190 :=
  advance (k:=29) (by decide) (bound32x202 six seven) (bound31x202 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x204 (six : SixAt25) (seven : SevenAt29) : ManyGap 204 32 23394089517654529225938394040227443 :=
  advance (k:=29) (by decide) (bound32x203 six seven) (bound31x203 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x205 (six : SixAt25) (seven : SevenAt29) : ManyGap 205 32 24003420668122396964042366252056734 :=
  advance (k:=29) (by decide) (bound32x204 six seven) (bound31x204 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x206 (six : SixAt25) (seven : SevenAt29) : ManyGap 206 32 24423904408779828990318591386652739 :=
  advance (k:=29) (by decide) (bound32x205 six seven) (bound31x205 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x207 (six : SixAt25) (seven : SevenAt29) : ManyGap 207 32 24618632840648253210414096767390130 :=
  advance (k:=29) (by decide) (bound32x206 six seven) (bound31x206 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x208 (six : SixAt25) (seven : SevenAt29) : ManyGap 208 32 24543791037438659854273114163204103 :=
  advance (k:=29) (by decide) (bound32x207 six seven) (bound31x207 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x209 (six : SixAt25) (seven : SevenAt29) : ManyGap 209 32 24147420952142706607768330289739016 :=
  advance (k:=29) (by decide) (bound32x208 six seven) (bound31x208 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x210 (six : SixAt25) (seven : SevenAt29) : ManyGap 210 32 23367974083059138260161661731195407 :=
  improve (k:=29) (by decide) (by decide) (bound32x209 six seven) (bound31x209 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x211 (six : SixAt25) (seven : SevenAt29) : ManyGap 211 32 22132618480583019519546802301524632 :=
  improve (k:=29) (by decide) (by decide) (bound32x210 six seven) (bound31x210 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x212 (six : SixAt25) (seven : SevenAt29) : ManyGap 212 32 20623230716605745124090098028574093 :=
  improve (k:=29) (by decide) (by decide) (bound32x211 six seven) (bound31x211 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x213 (six : SixAt25) (seven : SevenAt29) : ManyGap 213 32 18819527263383594152380201188755504 :=
  improve (k:=29) (by decide) (by decide) (bound32x212 six seven) (range31 six seven 212 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x214 (six : SixAt25) (seven : SevenAt29) : ManyGap 214 32 16666471590528756416911415422347915 :=
  improve (k:=29) (by decide) (by decide) (bound32x213 six seven) (range31 six seven 213 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x215 (six : SixAt25) (seven : SevenAt29) : ManyGap 215 32 14099169393047999176396235898500062 :=
  improve (k:=29) (by decide) (by decide) (bound32x214 six seven) (range31 six seven 214 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x216 (six : SixAt25) (seven : SevenAt29) : ManyGap 216 32 11041179628976660373387022285195385 :=
  improve (k:=29) (by decide) (by decide) (bound32x215 six seven) (range31 six seven 215 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x217 (six : SixAt25) (seven : SevenAt29) : ManyGap 217 32 7402549149188930369806429406105796 :=
  improve (k:=29) (by decide) (by decide) (bound32x216 six seven) (range31 six seven 216 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x218 (six : SixAt25) (seven : SevenAt29) : ManyGap 218 32 3077527778084878189079805607621147 :=
  improve (k:=29) (by decide) (by decide) (bound32x217 six seven) (range31 six seven 217 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound32x219 (six : SixAt25) (seven : SevenAt29) : ManyGap 219 32 219 :=
  advance (k:=29) (by decide) (bound32x218 six seven) (range31 six seven 218 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range32 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 219, ManyGap n 32 219 :=
  many_up (k:=29) (by decide) (by decide) (bound32x219 six seven)
    (fun j hj => single31 six seven j (by omega))

theorem ready32 (six : SixAt25) (seven : SevenAt29) (hn : 216 ≤ n) :
    ∃ d, ManyGap n 32 d ∧ d ≤ (n-36).choose 30 := by
  by_cases e216 : n = 216
  · subst n
    exact ⟨_,(bound32x216 six seven),by decide +kernel⟩
  by_cases e217 : n = 217
  · subst n
    exact ⟨_,(bound32x217 six seven),by decide +kernel⟩
  by_cases e218 : n = 218
  · subst n
    exact ⟨_,(bound32x218 six seven),by decide +kernel⟩
  have hm : 219 ≤ n := by omega
  exact ⟨_,range32 six seven n hm,
    Nat.le_trans (by decide +kernel : 219 ≤ Nat.choose 183 30)
      (Nat.choose_le_choose 30 (Nat.sub_le_sub_right hm 36))⟩

theorem single32 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 216, Omit n 32 35 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready32 six seven hn
  exact ceiling_of_many (k:=31) (by omega) le_rfl h c

theorem restricted32 (six : SixAt25) (seven : SevenAt29)
    (hn : 216 ≤ n) : MixedResult n 32 := by
  obtain ⟨d,h,c⟩ := ready32 six seven hn
  exact mixed_of_many (k:=31) (by decide) (by omega) le_rfl h c

theorem loss32x210 (six : SixAt25) (seven : SevenAt29) : Margin 210 32 5634255081517549254250407681214197 :=
  margin_of_many (k:=31) (by decide) (bound32x210 six seven) (by decide +kernel) (by decide +kernel)

theorem loss32x211 (six : SixAt25) (seven : SevenAt29) : Margin 211 32 13039987863132765723492274178707638 :=
  margin_of_many (k:=31) (by decide) (bound32x211 six seven) (by decide +kernel) (by decide +kernel)

theorem loss32x212 (six : SixAt25) (seven : SevenAt29) : Margin 212 32 21981453719591312191017257930275187 :=
  margin_of_many (k:=31) (by decide) (bound32x212 six seven) (by decide +kernel) (by decide +kernel)

theorem loss32x213 (six : SixAt25) (seven : SevenAt29) : Margin 213 32 32726623029272009630252138521661536 :=
  margin_of_many (k:=31) (by decide) (bound32x213 six seven) (by decide +kernel) (by decide +kernel)

theorem loss32x214 (six : SixAt25) (seven : SevenAt29) : Margin 214 32 45624848011807544804955804879455685 :=
  margin_of_many (k:=31) (by decide) (bound32x214 six seven) (by decide +kernel) (by decide +kernel)

theorem loss32x215 (six : SixAt25) (seven : SevenAt29) : Margin 215 32 61090375191823837220174650761097898 :=
  margin_of_many (k:=31) (by decide) (bound32x215 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary32 (six : SixAt25) (seven : SevenAt29)
    (hn : 210 ≤ n) : StarResult n 32 := by
  by_cases e210 : n = 210
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss32x210 six seven)
  by_cases e211 : n = 211
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss32x211 six seven)
  by_cases e212 : n = 212
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss32x212 six seven)
  by_cases e213 : n = 213
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss32x213 six seven)
  by_cases e214 : n = 214
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss32x214 six seven)
  by_cases e215 : n = 215
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss32x215 six seven)
  have hm : 216 ≤ n := by omega
  exact stars_of_mixed (k:=31) (restricted32 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary32
#print axioms Erdos1020.Exterior.restricted32
