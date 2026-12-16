import Beyond35

/-! Explicit numerical deductions at rank 36. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound36x144 : ManyGap 144 36 1902631845816344200596883905067840 :=
  at_boundary (r:=36) (by decide) (by decide +kernel)

theorem bound36x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 36 2446094654529129804782052948739131 :=
  advance (k:=33) (by decide) (bound36x144) (bound35x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 36 3136159635370282028564080497685562 :=
  advance (k:=33) (by decide) (bound36x145 six seven) (bound35x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 36 4010049165669102083989408380143778 :=
  advance (k:=33) (by decide) (bound36x146 six seven) (bound35x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 36 5113845334745618267543975590361218 :=
  advance (k:=33) (by decide) (bound36x147 six seven) (bound35x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 36 6504456989282981910738636540637760 :=
  advance (k:=33) (by decide) (bound36x148 six seven) (bound35x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 36 8251991460715217774948602671255512 :=
  advance (k:=33) (by decide) (bound36x149 six seven) (bound35x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 36 10442607398522216857013880344240016 :=
  advance (k:=33) (by decide) (bound36x150 six seven) (bound35x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 36 13181938188807578322861993248579410 :=
  advance (k:=33) (by decide) (bound36x151 six seven) (bound35x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 36 16599190459196479208242447640288380 :=
  advance (k:=33) (by decide) (bound36x152 six seven) (bound35x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 36 20852039406199974190976514083838776 :=
  advance (k:=33) (by decide) (bound36x153 six seven) (bound35x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 36 26132462399142370426774475253869954 :=
  advance (k:=33) (by decide) (bound36x154 six seven) (bound35x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 36 32673674807277258938148303051403088 :=
  advance (k:=33) (by decide) (bound36x155 six seven) (bound35x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 36 40758357577674923934740137397877535 :=
  advance (k:=33) (by decide) (bound36x156 six seven) (bound35x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 36 50728395096004315763424484682824718 :=
  advance (k:=33) (by decide) (bound36x157 six seven) (bound35x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 36 62996374645410692577959333257069604 :=
  advance (k:=33) (by decide) (bound36x158 six seven) (bound35x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 36 78059135712698575710238508337342307 :=
  advance (k:=33) (by decide) (bound36x159 six seven) (bound35x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 36 96513698862403148440874323372685331 :=
  advance (k:=33) (by decide) (bound36x160 six seven) (bound35x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 36 119075950303889184089763183324249727 :=
  advance (k:=33) (by decide) (bound36x161 six seven) (bound35x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 36 146602510013370646087982217415650676 :=
  advance (k:=33) (by decide) (bound36x162 six seven) (bound35x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 36 180116268735877265555722864414760958 :=
  advance (k:=33) (by decide) (bound36x163 six seven) (bound35x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 36 220836142760970262512322403902471115 :=
  advance (k:=33) (by decide) (bound36x164 six seven) (bound35x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 36 270211665392501369374836110898400656 :=
  advance (k:=33) (by decide) (bound36x165 six seven) (bound35x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 36 329963110826888070950485092981135606 :=
  advance (k:=33) (by decide) (bound36x166 six seven) (bound35x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 36 402127929966021563181241687916943074 :=
  advance (k:=33) (by decide) (bound36x167 six seven) (bound35x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 36 489114368687710582998333074653229808 :=
  advance (k:=33) (by decide) (bound36x168 six seven) (bound35x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 36 593763237337585293732146477766524978 :=
  advance (k:=33) (by decide) (bound36x169 six seven) (bound35x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 36 719418905610172398363969221157860858 :=
  advance (k:=33) (by decide) (bound36x170 six seven) (bound35x170 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 36 870010709296164089823390673398770978 :=
  advance (k:=33) (by decide) (bound36x171 six seven) (bound35x171 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 36 1050146074117102873494591505295712236 :=
  advance (k:=33) (by decide) (bound36x172 six seven) (bound35x172 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 36 1265216786318502497348476046972802035 :=
  advance (k:=33) (by decide) (bound36x173 six seven) (bound35x173 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 36 1521519968805519761118829828268958288 :=
  advance (k:=33) (by decide) (bound36x174 six seven) (bound35x174 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 36 1826395453961171260404520238162009948 :=
  advance (k:=33) (by decide) (bound36x175 six seven) (bound35x175 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 36 2188381378008956740379680738959965189 :=
  advance (k:=33) (by decide) (bound36x176 six seven) (bound35x176 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 36 2617389954443161449990153712878272043 :=
  advance (k:=33) (by decide) (bound36x177 six seven) (bound35x177 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x179 (six : SixAt25) (seven : SevenAt29) : ManyGap 179 36 3124905512613860922353430256157344956 :=
  advance (k:=33) (by decide) (bound36x178 six seven) (bound35x178 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x180 (six : SixAt25) (seven : SevenAt29) : ManyGap 180 36 3724207008341184697021948381573530532 :=
  advance (k:=33) (by decide) (bound36x179 six seven) (bound35x179 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x181 (six : SixAt25) (seven : SevenAt29) : ManyGap 181 36 4430617321996081813774016568117231857 :=
  advance (k:=33) (by decide) (bound36x180 six seven) (bound35x180 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x182 (six : SixAt25) (seven : SevenAt29) : ManyGap 182 36 5261781750450749846983773639109443404 :=
  advance (k:=33) (by decide) (bound36x181 six seven) (bound35x181 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x183 (six : SixAt25) (seven : SevenAt29) : ManyGap 183 36 6237978166193683740749430965307242784 :=
  advance (k:=33) (by decide) (bound36x182 six seven) (bound35x182 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x184 (six : SixAt25) (seven : SevenAt29) : ManyGap 184 36 7382461351922939372210936774161216896 :=
  advance (k:=33) (by decide) (bound36x183 six seven) (bound35x183 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x185 (six : SixAt25) (seven : SevenAt29) : ManyGap 185 36 8721844012699610440195316113205866110 :=
  advance (k:=33) (by decide) (bound36x184 six seven) (bound35x184 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x186 (six : SixAt25) (seven : SevenAt29) : ManyGap 186 36 10286516909565234008697598123870911529 :=
  advance (k:=33) (by decide) (bound36x185 six seven) (bound35x185 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x187 (six : SixAt25) (seven : SevenAt29) : ManyGap 187 36 12111110437568729306026727915189205046 :=
  advance (k:=33) (by decide) (bound36x186 six seven) (bound35x186 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x188 (six : SixAt25) (seven : SevenAt29) : ManyGap 188 36 14234999774425837706310321550664909440 :=
  advance (k:=33) (by decide) (bound36x187 six seven) (bound35x187 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x189 (six : SixAt25) (seven : SevenAt29) : ManyGap 189 36 16702855438004331502592751284911548341 :=
  advance (k:=33) (by decide) (bound36x188 six seven) (bound35x188 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x190 (six : SixAt25) (seven : SevenAt29) : ManyGap 190 36 19565240692912028662968166138143675186 :=
  advance (k:=33) (by decide) (bound36x189 six seven) (bound35x189 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x191 (six : SixAt25) (seven : SevenAt29) : ManyGap 191 36 22879256716481239321017885442563969510 :=
  advance (k:=33) (by decide) (bound36x190 six seven) (bound35x190 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x192 (six : SixAt25) (seven : SevenAt29) : ManyGap 192 36 26709235745947079934829931417494848292 :=
  advance (k:=33) (by decide) (bound36x191 six seven) (bound35x191 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x193 (six : SixAt25) (seven : SevenAt29) : ManyGap 193 36 31127481550977366238184676898496821893 :=
  advance (k:=33) (by decide) (bound36x192 six seven) (bound35x192 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x194 (six : SixAt25) (seven : SevenAt29) : ManyGap 194 36 36215055517162239463265638847219692035 :=
  advance (k:=33) (by decide) (bound36x193 six seven) (bound35x193 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x195 (six : SixAt25) (seven : SevenAt29) : ManyGap 195 36 42062605351029501824324635122554025361 :=
  advance (k:=33) (by decide) (bound36x194 six seven) (bound35x194 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x196 (six : SixAt25) (seven : SevenAt29) : ManyGap 196 36 48771231883366295138565732785238593950 :=
  advance (k:=33) (by decide) (bound36x195 six seven) (bound35x195 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x197 (six : SixAt25) (seven : SevenAt29) : ManyGap 197 36 56453387604992590481119190239960717657 :=
  advance (k:=33) (by decide) (bound36x196 six seven) (bound35x196 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x198 (six : SixAt25) (seven : SevenAt29) : ManyGap 198 36 65233798358294747641425010373455601600 :=
  advance (k:=33) (by decide) (bound36x197 six seven) (bound35x197 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x199 (six : SixAt25) (seven : SevenAt29) : ManyGap 199 36 75250396958567623621301685389896295295 :=
  advance (k:=33) (by decide) (bound36x198 six seven) (bound35x198 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x200 (six : SixAt25) (seven : SevenAt29) : ManyGap 200 36 86655254348549347334379642594820148766 :=
  advance (k:=33) (by decide) (bound36x199 six seven) (bound35x199 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x201 (six : SixAt25) (seven : SevenAt29) : ManyGap 201 36 99615490706381156833742797789589971720 :=
  advance (k:=33) (by decide) (bound36x200 six seven) (bound35x200 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x202 (six : SixAt25) (seven : SevenAt29) : ManyGap 202 36 114314145369425486345006791389419195959 :=
  advance (k:=33) (by decide) (bound36x201 six seven) (bound35x201 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x203 (six : SixAt25) (seven : SevenAt29) : ManyGap 203 36 130950980190279694489069727269881515656 :=
  advance (k:=33) (by decide) (bound36x202 six seven) (bound35x202 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x204 (six : SixAt25) (seven : SevenAt29) : ManyGap 204 36 149743185879821685975667840709429315590 :=
  advance (k:=33) (by decide) (bound36x203 six seven) (bound35x203 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x205 (six : SixAt25) (seven : SevenAt29) : ManyGap 205 36 170925954865736279476181616651155712301 :=
  advance (k:=33) (by decide) (bound36x204 six seven) (bound35x204 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x206 (six : SixAt25) (seven : SevenAt29) : ManyGap 206 36 194752877028097809753048424501302614500 :=
  advance (k:=33) (by decide) (bound36x205 six seven) (bound35x205 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x207 (six : SixAt25) (seven : SevenAt29) : ManyGap 207 36 221496106160164104902821963191909254516 :=
  advance (k:=33) (by decide) (bound36x206 six seven) (bound35x206 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x208 (six : SixAt25) (seven : SevenAt29) : ManyGap 208 36 251446240210319534719739352579307499993 :=
  advance (k:=33) (by decide) (bound36x207 six seven) (bound35x207 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x209 (six : SixAt25) (seven : SevenAt29) : ManyGap 209 36 284911857948831811871472505576590592397 :=
  advance (k:=33) (by decide) (bound36x208 six seven) (bound35x208 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x210 (six : SixAt25) (seven : SevenAt29) : ManyGap 210 36 322218643697675005056250722792224162629 :=
  advance (k:=33) (by decide) (bound36x209 six seven) (bound35x209 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x211 (six : SixAt25) (seven : SevenAt29) : ManyGap 211 36 363708018736972936075528285191654800620 :=
  advance (k:=33) (by decide) (bound36x210 six seven) (bound35x210 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x212 (six : SixAt25) (seven : SevenAt29) : ManyGap 212 36 409735182603852374032691121115904647348 :=
  advance (k:=33) (by decide) (bound36x211 six seven) (bound35x211 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x213 (six : SixAt25) (seven : SevenAt29) : ManyGap 213 36 460666449315790389011771934740782349815 :=
  advance (k:=33) (by decide) (bound36x212 six seven) (bound35x212 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x214 (six : SixAt25) (seven : SevenAt29) : ManyGap 214 36 516875742099533029687776168416346780394 :=
  advance (k:=33) (by decide) (bound36x213 six seven) (bound35x213 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x215 (six : SixAt25) (seven : SevenAt29) : ManyGap 215 36 578740084927689733018918412294476490932 :=
  advance (k:=33) (by decide) (bound36x214 six seven) (bound35x214 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x216 (six : SixAt25) (seven : SevenAt29) : ManyGap 216 36 646634167376147367150526633738925884745 :=
  advance (k:=33) (by decide) (bound36x215 six seven) (bound35x215 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x217 (six : SixAt25) (seven : SevenAt29) : ManyGap 217 36 720923837728779550532086781550674113933 :=
  advance (k:=33) (by decide) (bound36x216 six seven) (bound35x216 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x218 (six : SixAt25) (seven : SevenAt29) : ManyGap 218 36 801958321650612670755794260795233284515 :=
  advance (k:=33) (by decide) (bound36x217 six seven) (bound35x217 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x219 (six : SixAt25) (seven : SevenAt29) : ManyGap 219 36 890060927037825007361867340963834636882 :=
  advance (k:=33) (by decide) (bound36x218 six seven) (bound35x218 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x220 (six : SixAt25) (seven : SevenAt29) : ManyGap 220 36 985517952578895125479400996193412215706 :=
  advance (k:=33) (by decide) (bound36x219 six seven) (bound35x219 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x221 (six : SixAt25) (seven : SevenAt29) : ManyGap 221 36 1088565467073034459011612621597980400799 :=
  advance (k:=33) (by decide) (bound36x220 six seven) (bound35x220 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x222 (six : SixAt25) (seven : SevenAt29) : ManyGap 222 36 1199373567430702011919878732873052771912 :=
  advance (k:=33) (by decide) (bound36x221 six seven) (bound35x221 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x223 (six : SixAt25) (seven : SevenAt29) : ManyGap 223 36 1318029712202013829467318054880219760195 :=
  advance (k:=33) (by decide) (bound36x222 six seven) (bound35x222 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x224 (six : SixAt25) (seven : SevenAt29) : ManyGap 224 36 1444522564321643001591638723710960041689 :=
  advance (k:=33) (by decide) (bound36x223 six seven) (bound35x223 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x225 (six : SixAt25) (seven : SevenAt29) : ManyGap 225 36 1578722799905625152070932615321996230862 :=
  advance (k:=33) (by decide) (bound36x224 six seven) (bound35x224 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x226 (six : SixAt25) (seven : SevenAt29) : ManyGap 226 36 1720360336581944556142549538773578143097 :=
  advance (k:=33) (by decide) (bound36x225 six seven) (bound35x225 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x227 (six : SixAt25) (seven : SevenAt29) : ManyGap 227 36 1868997340513209587656632041694864686640 :=
  advance (k:=33) (by decide) (bound36x226 six seven) (bound35x226 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x228 (six : SixAt25) (seven : SevenAt29) : ManyGap 228 36 2023996261369427136355895528989032937188 :=
  advance (k:=33) (by decide) (bound36x227 six seven) (bound35x227 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x229 (six : SixAt25) (seven : SevenAt29) : ManyGap 229 36 2184482016574049567552714866670762107201 :=
  advance (k:=33) (by decide) (bound36x228 six seven) (bound35x228 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x230 (six : SixAt25) (seven : SevenAt29) : ManyGap 230 36 2349297297349330449596955309195474813448 :=
  advance (k:=33) (by decide) (bound36x229 six seven) (bound35x229 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x231 (six : SixAt25) (seven : SevenAt29) : ManyGap 231 36 2517033913436176491952477013619106494711 :=
  advance (k:=33) (by decide) (bound36x230 six seven) (bound35x230 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x232 (six : SixAt25) (seven : SevenAt29) : ManyGap 232 36 2686012263644304403816814788767001666039 :=
  advance (k:=33) (by decide) (bound36x231 six seven) (bound35x231 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x233 (six : SixAt25) (seven : SevenAt29) : ManyGap 233 36 2854231026251043340247384984697046210721 :=
  advance (k:=33) (by decide) (bound36x232 six seven) (bound35x232 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x234 (six : SixAt25) (seven : SevenAt29) : ManyGap 234 36 3019307890275177456588387758947763434468 :=
  advance (k:=33) (by decide) (bound36x233 six seven) (bound35x233 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x235 (six : SixAt25) (seven : SevenAt29) : ManyGap 235 36 3178409796640470206975928154406857561828 :=
  advance (k:=33) (by decide) (bound36x234 six seven) (bound35x234 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x236 (six : SixAt25) (seven : SevenAt29) : ManyGap 236 36 3328170907500430884746818853539655937237 :=
  advance (k:=33) (by decide) (bound36x235 six seven) (bound35x235 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x237 (six : SixAt25) (seven : SevenAt29) : ManyGap 237 36 3464596231946783193739898760359297270987 :=
  advance (k:=33) (by decide) (bound36x236 six seven) (bound35x236 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x238 (six : SixAt25) (seven : SevenAt29) : ManyGap 238 36 3583154545641512856601766608032494583902 :=
  advance (k:=33) (by decide) (bound36x237 six seven) (bound35x237 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x239 (six : SixAt25) (seven : SevenAt29) : ManyGap 239 36 3680427776641711808092231605397053498202 :=
  advance (k:=33) (by decide) (bound36x238 six seven) (bound35x238 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x240 (six : SixAt25) (seven : SevenAt29) : ManyGap 240 36 3752368176043899527216008130385439196175 :=
  advance (k:=33) (by decide) (bound36x239 six seven) (bound35x239 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x241 (six : SixAt25) (seven : SevenAt29) : ManyGap 241 36 3794186728084335301790927694223271030933 :=
  advance (k:=33) (by decide) (bound36x240 six seven) (bound35x240 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x242 (six : SixAt25) (seven : SevenAt29) : ManyGap 242 36 3800222556687334343694669436413750789268 :=
  advance (k:=33) (by decide) (bound36x241 six seven) (bound35x241 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x243 (six : SixAt25) (seven : SevenAt29) : ManyGap 243 36 3763790222144739859294091004829470916780 :=
  advance (k:=33) (by decide) (bound36x242 six seven) (bound35x242 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x244 (six : SixAt25) (seven : SevenAt29) : ManyGap 244 36 3677001314845888219547603843193440207709 :=
  advance (k:=33) (by decide) (bound36x243 six seven) (bound35x243 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x245 (six : SixAt25) (seven : SevenAt29) : ManyGap 245 36 3530556193188708635737612204749717980535 :=
  improve (k:=33) (by decide) (by decide) (bound36x244 six seven) (bound35x244 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x246 (six : SixAt25) (seven : SevenAt29) : ManyGap 246 36 3327939281250450810437475065118678316630 :=
  improve (k:=33) (by decide) (by decide) (bound36x245 six seven) (bound35x245 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x247 (six : SixAt25) (seven : SevenAt29) : ManyGap 247 36 3087055807816423328043429468442907600875 :=
  improve (k:=33) (by decide) (by decide) (bound36x246 six seven) (range35 six seven 246 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x248 (six : SixAt25) (seven : SevenAt29) : ManyGap 248 36 2800937859263963113419816309362808227094 :=
  improve (k:=33) (by decide) (by decide) (bound36x247 six seven) (range35 six seven 247 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x249 (six : SixAt25) (seven : SevenAt29) : ManyGap 249 36 2461395397496313232165238037591403990943 :=
  improve (k:=33) (by decide) (by decide) (bound36x248 six seven) (range35 six seven 248 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x250 (six : SixAt25) (seven : SevenAt29) : ManyGap 250 36 2058809997912019574807151781615910062210 :=
  improve (k:=33) (by decide) (by decide) (bound36x249 six seven) (range35 six seven 249 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x251 (six : SixAt25) (seven : SevenAt29) : ManyGap 251 36 1581895125884017378408475595455455331775 :=
  improve (k:=33) (by decide) (by decide) (bound36x250 six seven) (range35 six seven 250 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x252 (six : SixAt25) (seven : SevenAt29) : ManyGap 252 36 1017417739917180361675497176104674415670 :=
  improve (k:=33) (by decide) (by decide) (bound36x251 six seven) (range35 six seven 251 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x253 (six : SixAt25) (seven : SevenAt29) : ManyGap 253 36 349875231233677320934946370526852956743 :=
  improve (k:=33) (by decide) (by decide) (bound36x252 six seven) (range35 six seven 252 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound36x254 (six : SixAt25) (seven : SevenAt29) : ManyGap 254 36 254 :=
  advance (k:=33) (by decide) (bound36x253 six seven) (range35 six seven 253 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range36 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 254, ManyGap n 36 254 :=
  many_up (k:=33) (by decide) (by decide) (bound36x254 six seven)
    (fun j hj => single35 six seven j (by omega))

theorem ready36 (six : SixAt25) (seven : SevenAt29) (hn : 251 ≤ n) :
    ∃ d, ManyGap n 36 d ∧ d ≤ (n-40).choose 34 := by
  by_cases e251 : n = 251
  · subst n
    exact ⟨_,(bound36x251 six seven),by decide +kernel⟩
  by_cases e252 : n = 252
  · subst n
    exact ⟨_,(bound36x252 six seven),by decide +kernel⟩
  by_cases e253 : n = 253
  · subst n
    exact ⟨_,(bound36x253 six seven),by decide +kernel⟩
  have hm : 254 ≤ n := by omega
  exact ⟨_,range36 six seven n hm,
    Nat.le_trans (by decide +kernel : 254 ≤ Nat.choose 214 34)
      (Nat.choose_le_choose 34 (Nat.sub_le_sub_right hm 40))⟩

theorem single36 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 251, Omit n 36 39 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready36 six seven hn
  exact ceiling_of_many (k:=35) (by omega) le_rfl h c

theorem restricted36 (six : SixAt25) (seven : SevenAt29)
    (hn : 251 ≤ n) : MixedResult n 36 := by
  obtain ⟨d,h,c⟩ := ready36 six seven hn
  exact mixed_of_many (k:=35) (by decide) (by omega) le_rfl h c

theorem loss36x244 (six : SixAt25) (seven : SevenAt29) : Margin 244 36 566837403910221961972399398954992272611 :=
  margin_of_many (k:=35) (by decide) (bound36x244 six seven) (by decide +kernel) (by decide +kernel)

theorem loss36x245 (six : SixAt25) (seven : SevenAt29) : Margin 245 36 1578285227380141839847079807393150116205 :=
  margin_of_many (k:=35) (by decide) (bound36x245 six seven) (by decide +kernel) (by decide +kernel)

theorem loss36x246 (six : SixAt25) (seven : SevenAt29) : Margin 246 36 2816178312549566894591186186192386538110 :=
  margin_of_many (k:=35) (by decide) (bound36x246 six seven) (by decide +kernel) (by decide +kernel)

theorem loss36x247 (six : SixAt25) (seven : SevenAt29) : Margin 247 36 4294954871153019431729338161667393676015 :=
  margin_of_many (k:=35) (by decide) (bound36x247 six seven) (by decide +kernel) (by decide +kernel)

theorem loss36x248 (six : SixAt25) (seven : SevenAt29) : Margin 248 36 6059849378308932183491103296222500187946 :=
  margin_of_many (k:=35) (by decide) (bound36x248 six seven) (by decide +kernel) (by decide +kernel)

theorem loss36x249 (six : SixAt25) (seven : SevenAt29) : Margin 249 36 8164286347232494816507446702549010936273 :=
  margin_of_many (k:=35) (by decide) (bound36x249 six seven) (by decide +kernel) (by decide +kernel)

theorem loss36x250 (six : SixAt25) (seven : SevenAt29) : Margin 250 36 10671308715740351106881876364851015613578 :=
  margin_of_many (k:=35) (by decide) (bound36x250 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary36 (six : SixAt25) (seven : SevenAt29)
    (hn : 244 ≤ n) : StarResult n 36 := by
  by_cases e244 : n = 244
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss36x244 six seven)
  by_cases e245 : n = 245
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss36x245 six seven)
  by_cases e246 : n = 246
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss36x246 six seven)
  by_cases e247 : n = 247
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss36x247 six seven)
  by_cases e248 : n = 248
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss36x248 six seven)
  by_cases e249 : n = 249
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss36x249 six seven)
  by_cases e250 : n = 250
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss36x250 six seven)
  have hm : 251 ≤ n := by omega
  exact stars_of_mixed (k:=35) (restricted36 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary36
#print axioms Erdos1020.Exterior.restricted36
