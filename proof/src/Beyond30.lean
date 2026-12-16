import Beyond29

/-! Explicit numerical deductions at rank 30. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound30x120 : ManyGap 120 30 2857229821632103686810927668 :=
  at_boundary (r:=30) (by decide) (by decide +kernel)

theorem bound30x121 (six : SixAt25) (seven : SevenAt29) : ManyGap 121 30 3637218803447616583567749813 :=
  advance (k:=27) (by decide) (bound30x120) (bound29x120 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x122 (six : SixAt25) (seven : SevenAt29) : ManyGap 122 30 4614007103328557144863587136 :=
  advance (k:=27) (by decide) (bound30x121 six seven) (bound29x121 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x123 (six : SixAt25) (seven : SevenAt29) : ManyGap 123 30 5833167673949961812209035053 :=
  advance (k:=27) (by decide) (bound30x122 six seven) (bound29x122 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x124 (six : SixAt25) (seven : SevenAt29) : ManyGap 124 30 7349870438246614627175788158 :=
  advance (k:=27) (by decide) (bound30x123 six seven) (bound29x123 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x125 (six : SixAt25) (seven : SevenAt29) : ManyGap 125 30 9230695405198651066449835027 :=
  advance (k:=27) (by decide) (bound30x124 six seven) (bound29x124 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x126 (six : SixAt25) (seven : SevenAt29) : ManyGap 126 30 11555746154422791581015052666 :=
  advance (k:=27) (by decide) (bound30x125 six seven) (bound29x125 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x127 (six : SixAt25) (seven : SevenAt29) : ManyGap 127 30 14421105340941074491192488074 :=
  advance (k:=27) (by decide) (bound30x126 six seven) (bound29x126 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x128 (six : SixAt25) (seven : SevenAt29) : ManyGap 128 30 17941678124043014119238599176 :=
  advance (k:=27) (by decide) (bound30x127 six seven) (bound29x127 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 30 22254473812736040595080244498 :=
  advance (k:=27) (by decide) (bound30x128 six seven) (bound29x128 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 30 27522380476682058223266863732 :=
  advance (k:=27) (by decide) (bound30x129 six seven) (bound29x129 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x131 (six : SixAt25) (seven : SevenAt29) : ManyGap 131 30 33938491705504228976866418302 :=
  advance (k:=27) (by decide) (bound30x130 six seven) (bound29x130 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x132 (six : SixAt25) (seven : SevenAt29) : ManyGap 132 30 41731048996895488795839032566 :=
  advance (k:=27) (by decide) (bound30x131 six seven) (bound29x131 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 30 51169067274974855539106705510 :=
  advance (k:=27) (by decide) (bound30x132 six seven) (bound29x132 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 30 62568714613088762320538995580 :=
  advance (k:=27) (by decide) (bound30x133 six seven) (bound29x133 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 30 76300520149705657369905408704 :=
  advance (k:=27) (by decide) (bound30x134 six seven) (bound29x134 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 30 92797486185881807593088746000 :=
  advance (k:=27) (by decide) (bound30x135 six seven) (bound29x135 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 30 112564181225854764125054118922 :=
  advance (k:=27) (by decide) (bound30x136 six seven) (bound29x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 30 136186889889361225862493549000 :=
  advance (k:=27) (by decide) (bound30x137 six seven) (bound29x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 30 164344892808111293754860061420 :=
  advance (k:=27) (by decide) (bound30x138 six seven) (bound29x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 30 197822944375783035011824454586 :=
  advance (k:=27) (by decide) (bound30x139 six seven) (bound29x139 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 30 237525008014224597811287586728 :=
  advance (k:=27) (by decide) (bound30x140 six seven) (bound29x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 30 284489296800341440122963581826 :=
  advance (k:=27) (by decide) (bound30x141 six seven) (bound29x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 30 339904651087727639089309019456 :=
  advance (k:=27) (by decide) (bound30x142 six seven) (bound29x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 30 405128263215631183733601379610 :=
  advance (k:=27) (by decide) (bound30x143 six seven) (bound29x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 30 481704731593990267060617070303 :=
  advance (k:=27) (by decide) (bound30x144 six seven) (bound29x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 30 571386392482364197721022802678 :=
  advance (k:=27) (by decide) (bound30x145 six seven) (bound29x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 30 676154836356822092682980685878 :=
  advance (k:=27) (by decide) (bound30x146 six seven) (bound29x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 30 798243465345142564499749605132 :=
  advance (k:=27) (by decide) (bound30x147 six seven) (bound29x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 30 940160886972686920743121727420 :=
  advance (k:=27) (by decide) (bound30x148 six seven) (bound29x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 30 1104714865213750228841945322530 :=
  advance (k:=27) (by decide) (bound30x149 six seven) (bound29x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 30 1295036459987052465650146843623 :=
  advance (k:=27) (by decide) (bound30x150 six seven) (bound29x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 30 1514603885650478728554863595086 :=
  advance (k:=27) (by decide) (bound30x151 six seven) (bound29x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 30 1767265516824856568077096482023 :=
  advance (k:=27) (by decide) (bound30x152 six seven) (bound29x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 30 2057261346662994150252945078589 :=
  advance (k:=27) (by decide) (bound30x153 six seven) (bound29x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 30 2389242054425244701731709894920 :=
  advance (k:=27) (by decide) (bound30x154 six seven) (bound29x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 30 2768284661139108060959622105434 :=
  advance (k:=27) (by decide) (bound30x155 six seven) (bound29x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 30 3199903538561771524345252777254 :=
  advance (k:=27) (by decide) (bound30x156 six seven) (bound29x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 30 3690055280982267056606019697724 :=
  advance (k:=27) (by decide) (bound30x157 six seven) (bound29x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 30 4245135825298647127508308239983 :=
  advance (k:=27) (by decide) (bound30x158 six seven) (bound29x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 30 4871968159452928128381402510542 :=
  advance (k:=27) (by decide) (bound30x159 six seven) (bound29x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 30 5577778623239518408664446078089 :=
  advance (k:=27) (by decide) (bound30x160 six seven) (bound29x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 30 6370159405245583798075191879899 :=
  advance (k:=27) (by decide) (bound30x161 six seven) (bound29x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 30 7257014363695370285556382773019 :=
  advance (k:=27) (by decide) (bound30x162 six seven) (bound29x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 30 8246484733769043413433470068982 :=
  advance (k:=27) (by decide) (bound30x163 six seven) (bound29x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 30 9346850613809933481900803058174 :=
  advance (k:=27) (by decide) (bound30x164 six seven) (bound29x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 30 10566406649839747836100714414370 :=
  advance (k:=27) (by decide) (bound30x165 six seven) (bound29x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 30 11913311505827382763521426045295 :=
  advance (k:=27) (by decide) (bound30x166 six seven) (bound29x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 30 13395405880024442308571322717585 :=
  advance (k:=27) (by decide) (bound30x167 six seven) (bound29x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 30 15019992836927714000203412126948 :=
  advance (k:=27) (by decide) (bound30x168 six seven) (bound29x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 30 16793573056842188977468723183325 :=
  advance (k:=27) (by decide) (bound30x169 six seven) (bound29x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 30 18721526230877572718523808436051 :=
  advance (k:=27) (by decide) (bound30x170 six seven) (bound29x170 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 30 20807728214105590426128183803816 :=
  advance (k:=27) (by decide) (bound30x171 six seven) (bound29x171 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 30 23054142031319989511597347716879 :=
  advance (k:=27) (by decide) (bound30x172 six seven) (bound29x172 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 30 25460420192952663393003226896868 :=
  advance (k:=27) (by decide) (bound30x173 six seven) (bound29x173 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 30 28023428456723264136933214538780 :=
  advance (k:=27) (by decide) (bound30x174 six seven) (bound29x174 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 30 30736676319330056046983266300981 :=
  advance (k:=27) (by decide) (bound30x175 six seven) (bound29x175 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 30 33589636913312978098611786112806 :=
  advance (k:=27) (by decide) (bound30x176 six seven) (bound29x176 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 30 36566935938142601844634404610559 :=
  advance (k:=27) (by decide) (bound30x177 six seven) (bound29x177 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x179 (six : SixAt25) (seven : SevenAt29) : ManyGap 179 30 39647385702688485643069227312113 :=
  advance (k:=27) (by decide) (bound30x178 six seven) (bound29x178 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x180 (six : SixAt25) (seven : SevenAt29) : ManyGap 180 30 42803398457963299390300293166679 :=
  advance (k:=27) (by decide) (bound30x179 six seven) (bound29x179 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x181 (six : SixAt25) (seven : SevenAt29) : ManyGap 181 30 46001725573031891092971533562195 :=
  advance (k:=27) (by decide) (bound30x180 six seven) (bound29x180 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x182 (six : SixAt25) (seven : SevenAt29) : ManyGap 182 30 49202351532844404870663731474199 :=
  advance (k:=27) (by decide) (bound30x181 six seven) (bound29x181 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x183 (six : SixAt25) (seven : SevenAt29) : ManyGap 183 30 52357182533548809082109737664229 :=
  advance (k:=27) (by decide) (bound30x182 six seven) (bound29x182 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x184 (six : SixAt25) (seven : SevenAt29) : ManyGap 184 30 55408493481017921916932503649071 :=
  advance (k:=27) (by decide) (bound30x183 six seven) (bound29x183 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x185 (six : SixAt25) (seven : SevenAt29) : ManyGap 185 30 58287091159016196956097788729335 :=
  advance (k:=27) (by decide) (bound30x184 six seven) (bound29x184 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x186 (six : SixAt25) (seven : SevenAt29) : ManyGap 186 30 60910144342006176440365565921455 :=
  advance (k:=27) (by decide) (bound30x185 six seven) (bound29x185 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x187 (six : SixAt25) (seven : SevenAt29) : ManyGap 187 30 63179483220056492055114538183504 :=
  advance (k:=27) (by decide) (bound30x186 six seven) (bound29x186 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x188 (six : SixAt25) (seven : SevenAt29) : ManyGap 188 30 65023406692619014944231273965785 :=
  advance (k:=27) (by decide) (bound30x187 six seven) (bound29x187 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x189 (six : SixAt25) (seven : SevenAt29) : ManyGap 189 30 66356347167237529640575266958861 :=
  advance (k:=27) (by decide) (bound30x188 six seven) (bound29x188 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x190 (six : SixAt25) (seven : SevenAt29) : ManyGap 190 30 67076316061827388327379451930685 :=
  advance (k:=27) (by decide) (bound30x189 six seven) (bound29x189 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x191 (six : SixAt25) (seven : SevenAt29) : ManyGap 191 30 67061901785860455467981172134980 :=
  advance (k:=27) (by decide) (bound30x190 six seven) (bound29x190 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x192 (six : SixAt25) (seven : SevenAt29) : ManyGap 192 30 66168745779710476121401219857199 :=
  advance (k:=27) (by decide) (bound30x191 six seven) (bound29x191 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x193 (six : SixAt25) (seven : SevenAt29) : ManyGap 193 30 64225410467473916346858081735895 :=
  advance (k:=27) (by decide) (bound30x192 six seven) (bound29x192 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x194 (six : SixAt25) (seven : SevenAt29) : ManyGap 194 30 61028539508856255723218614847071 :=
  improve (k:=27) (by decide) (by decide) (bound30x193 six seven) (bound29x193 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x195 (six : SixAt25) (seven : SevenAt29) : ManyGap 195 30 56944062303993139163928293689825 :=
  improve (k:=27) (by decide) (by decide) (bound30x194 six seven) (bound29x194 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x196 (six : SixAt25) (seven : SevenAt29) : ManyGap 196 30 52047034846673211118906812898067 :=
  improve (k:=27) (by decide) (by decide) (bound30x195 six seven) (range29 six seven 195 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x197 (six : SixAt25) (seven : SevenAt29) : ManyGap 197 30 46182947345260692241465123714621 :=
  improve (k:=27) (by decide) (by decide) (bound30x196 six seven) (range29 six seven 196 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x198 (six : SixAt25) (seven : SevenAt29) : ManyGap 198 30 39169246377858619624815407642811 :=
  improve (k:=27) (by decide) (by decide) (bound30x197 six seven) (range29 six seven 197 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x199 (six : SixAt25) (seven : SevenAt29) : ManyGap 199 30 30790484102209615051135073032061 :=
  improve (k:=27) (by decide) (by decide) (bound30x198 six seven) (range29 six seven 198 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x200 (six : SixAt25) (seven : SevenAt29) : ManyGap 200 30 20792669179096509885935348223895 :=
  improve (k:=27) (by decide) (by decide) (bound30x199 six seven) (range29 six seven 199 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x201 (six : SixAt25) (seven : SevenAt29) : ManyGap 201 30 8876694649713296016946009300017 :=
  improve (k:=27) (by decide) (by decide) (bound30x200 six seven) (range29 six seven 200 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound30x202 (six : SixAt25) (seven : SevenAt29) : ManyGap 202 30 202 :=
  advance (k:=27) (by decide) (bound30x201 six seven) (range29 six seven 201 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range30 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 202, ManyGap n 30 202 :=
  many_up (k:=27) (by decide) (by decide) (bound30x202 six seven)
    (fun j hj => single29 six seven j (by omega))

theorem ready30 (six : SixAt25) (seven : SevenAt29) (hn : 199 ≤ n) :
    ∃ d, ManyGap n 30 d ∧ d ≤ (n-34).choose 28 := by
  by_cases e199 : n = 199
  · subst n
    exact ⟨_,(bound30x199 six seven),by decide +kernel⟩
  by_cases e200 : n = 200
  · subst n
    exact ⟨_,(bound30x200 six seven),by decide +kernel⟩
  by_cases e201 : n = 201
  · subst n
    exact ⟨_,(bound30x201 six seven),by decide +kernel⟩
  have hm : 202 ≤ n := by omega
  exact ⟨_,range30 six seven n hm,
    Nat.le_trans (by decide +kernel : 202 ≤ Nat.choose 168 28)
      (Nat.choose_le_choose 28 (Nat.sub_le_sub_right hm 34))⟩

theorem single30 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 199, Omit n 30 33 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready30 six seven hn
  exact ceiling_of_many (k:=29) (by omega) le_rfl h c

theorem restricted30 (six : SixAt25) (seven : SevenAt29)
    (hn : 199 ≤ n) : MixedResult n 30 := by
  obtain ⟨d,h,c⟩ := ready30 six seven hn
  exact mixed_of_many (k:=29) (by decide) (by omega) le_rfl h c

theorem loss30x193 (six : SixAt25) (seven : SevenAt29) : Margin 193 30 10126955058775376135061218942864 :=
  margin_of_many (k:=29) (by decide) (bound30x193 six seven) (by decide +kernel) (by decide +kernel)

theorem loss30x194 (six : SixAt25) (seven : SevenAt29) : Margin 194 30 29572386897989122321127494686129 :=
  margin_of_many (k:=29) (by decide) (bound30x194 six seven) (by decide +kernel) (by decide +kernel)

theorem loss30x195 (six : SixAt25) (seven : SevenAt29) : Margin 195 30 53307979165611222539343855667335 :=
  margin_of_many (k:=29) (by decide) (bound30x195 six seven) (by decide +kernel) (by decide +kernel)

theorem loss30x196 (six : SixAt25) (seven : SevenAt29) : Margin 196 30 81940598890553250802581697440493 :=
  margin_of_many (k:=29) (by decide) (bound30x196 six seven) (by decide +kernel) (by decide +kernel)

theorem loss30x197 (six : SixAt25) (seven : SevenAt29) : Margin 197 30 116437306116907797943261228397291 :=
  margin_of_many (k:=29) (by decide) (bound30x197 six seven) (by decide +kernel) (by decide +kernel)

theorem loss30x198 (six : SixAt25) (seven : SevenAt29) : Margin 198 30 157947714310664417700590475426093 :=
  margin_of_many (k:=29) (by decide) (bound30x198 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary30 (six : SixAt25) (seven : SevenAt29)
    (hn : 193 ≤ n) : StarResult n 30 := by
  by_cases e193 : n = 193
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss30x193 six seven)
  by_cases e194 : n = 194
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss30x194 six seven)
  by_cases e195 : n = 195
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss30x195 six seven)
  by_cases e196 : n = 196
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss30x196 six seven)
  by_cases e197 : n = 197
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss30x197 six seven)
  by_cases e198 : n = 198
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss30x198 six seven)
  have hm : 199 ≤ n := by omega
  exact stars_of_mixed (k:=29) (restricted30 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary30
#print axioms Erdos1020.Exterior.restricted30
