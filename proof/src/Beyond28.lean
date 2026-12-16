import Beyond27

/-! Explicit numerical deductions at rank 28. Every inequality in an
application of the recurrence is reduced by the kernel. -/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem bound28x112 : ManyGap 112 28 32842500043399957969700656 :=
  at_boundary (r:=28) (by decide) (by decide +kernel)

theorem bound28x113 (six : SixAt25) (seven : SevenAt29) : ManyGap 113 28 41611486521053863166499355 :=
  advance (k:=25) (by decide) (bound28x112) (bound27x112 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x114 (six : SixAt25) (seven : SevenAt29) : ManyGap 114 28 52519722543655929853278981 :=
  advance (k:=25) (by decide) (bound28x113 six seven) (bound27x113 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x115 (six : SixAt25) (seven : SevenAt29) : ManyGap 115 28 66039552294280758263189763 :=
  advance (k:=25) (by decide) (bound28x114 six seven) (bound27x114 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x116 (six : SixAt25) (seven : SevenAt29) : ManyGap 116 28 82736473268667588048549482 :=
  advance (k:=25) (by decide) (bound28x115 six seven) (bound27x115 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x117 (six : SixAt25) (seven : SevenAt29) : ManyGap 117 28 103285195432327910004863335 :=
  advance (k:=25) (by decide) (bound28x116 six seven) (bound27x116 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x118 (six : SixAt25) (seven : SevenAt29) : ManyGap 118 28 128488018852384389784660505 :=
  advance (k:=25) (by decide) (bound28x117 six seven) (bound27x117 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x119 (six : SixAt25) (seven : SevenAt29) : ManyGap 119 28 159295779648201447274146071 :=
  advance (k:=25) (by decide) (bound28x118 six seven) (bound27x118 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x120 (six : SixAt25) (seven : SevenAt29) : ManyGap 120 28 196831624495119562538081754 :=
  advance (k:=25) (by decide) (bound28x119 six seven) (bound27x119 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x121 (six : SixAt25) (seven : SevenAt29) : ManyGap 121 28 242417880833623854831885546 :=
  advance (k:=25) (by decide) (bound28x120 six seven) (bound27x120 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x122 (six : SixAt25) (seven : SevenAt29) : ManyGap 122 28 297606292173700689033593166 :=
  advance (k:=25) (by decide) (bound28x121 six seven) (bound27x121 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x123 (six : SixAt25) (seven : SevenAt29) : ManyGap 123 28 364211884008511467534099303 :=
  advance (k:=25) (by decide) (bound28x122 six seven) (bound27x122 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x124 (six : SixAt25) (seven : SevenAt29) : ManyGap 124 28 444350714438331875208172600 :=
  advance (k:=25) (by decide) (bound28x123 six seven) (bound27x123 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x125 (six : SixAt25) (seven : SevenAt29) : ManyGap 125 28 540481742922000421442006160 :=
  advance (k:=25) (by decide) (bound28x124 six seven) (bound27x124 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x126 (six : SixAt25) (seven : SevenAt29) : ManyGap 126 28 655453018515632527044219596 :=
  advance (k:=25) (by decide) (bound28x125 six seven) (bound27x125 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x127 (six : SixAt25) (seven : SevenAt29) : ManyGap 127 28 792552342980274259514746533 :=
  advance (k:=25) (by decide) (bound28x126 six seven) (bound27x126 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x128 (six : SixAt25) (seven : SevenAt29) : ManyGap 128 28 955562501164508510523036906 :=
  advance (k:=25) (by decide) (bound28x127 six seven) (bound27x127 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x129 (six : SixAt25) (seven : SevenAt29) : ManyGap 129 28 1148821067385408619901982421 :=
  advance (k:=25) (by decide) (bound28x128 six seven) (bound27x128 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x130 (six : SixAt25) (seven : SevenAt29) : ManyGap 130 28 1377284690701529498325950710 :=
  advance (k:=25) (by decide) (bound28x129 six seven) (bound27x129 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x131 (six : SixAt25) (seven : SevenAt29) : ManyGap 131 28 1646597632083738417742202452 :=
  advance (k:=25) (by decide) (bound28x130 six seven) (bound27x130 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x132 (six : SixAt25) (seven : SevenAt29) : ManyGap 132 28 1963164167439960959964425054 :=
  advance (k:=25) (by decide) (bound28x131 six seven) (bound27x131 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x133 (six : SixAt25) (seven : SevenAt29) : ManyGap 133 28 2334224276127721139945851290 :=
  advance (k:=25) (by decide) (bound28x132 six seven) (bound27x132 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x134 (six : SixAt25) (seven : SevenAt29) : ManyGap 134 28 2767931797691990605088447492 :=
  advance (k:=25) (by decide) (bound28x133 six seven) (bound27x133 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x135 (six : SixAt25) (seven : SevenAt29) : ManyGap 135 28 3273433951387424425460147854 :=
  advance (k:=25) (by decide) (bound28x134 six seven) (bound27x134 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x136 (six : SixAt25) (seven : SevenAt29) : ManyGap 136 28 3860950763218439436910762892 :=
  advance (k:=25) (by decide) (bound28x135 six seven) (bound27x135 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x137 (six : SixAt25) (seven : SevenAt29) : ManyGap 137 28 4541852604217150452340765786 :=
  advance (k:=25) (by decide) (bound28x136 six seven) (bound27x136 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x138 (six : SixAt25) (seven : SevenAt29) : ManyGap 138 28 5328733644243548674665838038 :=
  advance (k:=25) (by decide) (bound28x137 six seven) (bound27x137 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x139 (six : SixAt25) (seven : SevenAt29) : ManyGap 139 28 6235478542955562302686911386 :=
  advance (k:=25) (by decide) (bound28x138 six seven) (bound27x138 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x140 (six : SixAt25) (seven : SevenAt29) : ManyGap 140 28 7277319117573067277499890464 :=
  advance (k:=25) (by decide) (bound28x139 six seven) (bound27x139 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x141 (six : SixAt25) (seven : SevenAt29) : ManyGap 141 28 8470877026532897604562137238 :=
  advance (k:=25) (by decide) (bound28x140 six seven) (bound27x140 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x142 (six : SixAt25) (seven : SevenAt29) : ManyGap 142 28 9834187666561775620680296128 :=
  advance (k:=25) (by decide) (bound28x141 six seven) (bound27x141 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x143 (six : SixAt25) (seven : SevenAt29) : ManyGap 143 28 11386699667168393104098853961 :=
  advance (k:=25) (by decide) (bound28x142 six seven) (bound27x142 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x144 (six : SixAt25) (seven : SevenAt29) : ManyGap 144 28 13149244604269892364837541582 :=
  advance (k:=25) (by decide) (bound28x143 six seven) (bound27x143 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x145 (six : SixAt25) (seven : SevenAt29) : ManyGap 145 28 15143970440643804780994744543 :=
  advance (k:=25) (by decide) (bound28x144 six seven) (bound27x144 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x146 (six : SixAt25) (seven : SevenAt29) : ManyGap 146 28 17394230870584577922386324190 :=
  advance (k:=25) (by decide) (bound28x145 six seven) (bound27x145 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x147 (six : SixAt25) (seven : SevenAt29) : ManyGap 147 28 19924421160301325826053918038 :=
  advance (k:=25) (by decide) (bound28x146 six seven) (bound27x146 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x148 (six : SixAt25) (seven : SevenAt29) : ManyGap 148 28 22759749188345894307331417774 :=
  advance (k:=25) (by decide) (bound28x147 six seven) (bound27x147 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x149 (six : SixAt25) (seven : SevenAt29) : ManyGap 149 28 25925928148161806168584678123 :=
  advance (k:=25) (by decide) (bound28x148 six seven) (bound27x148 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x150 (six : SixAt25) (seven : SevenAt29) : ManyGap 150 28 29448782682442548105701714458 :=
  advance (k:=25) (by decide) (bound28x149 six seven) (bound27x149 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x151 (six : SixAt25) (seven : SevenAt29) : ManyGap 151 28 33353769813348550327090385110 :=
  advance (k:=25) (by decide) (bound28x150 six seven) (bound27x150 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x152 (six : SixAt25) (seven : SevenAt29) : ManyGap 152 28 37665397292004162343295467013 :=
  advance (k:=25) (by decide) (bound28x151 six seven) (bound27x151 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x153 (six : SixAt25) (seven : SevenAt29) : ManyGap 153 28 42406518657852526869748102057 :=
  advance (k:=25) (by decide) (bound28x152 six seven) (bound27x152 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x154 (six : SixAt25) (seven : SevenAt29) : ManyGap 154 28 47597480366018577079913693413 :=
  advance (k:=25) (by decide) (bound28x153 six seven) (bound27x153 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x155 (six : SixAt25) (seven : SevenAt29) : ManyGap 155 28 53255091707946756452439300819 :=
  advance (k:=25) (by decide) (bound28x154 six seven) (bound27x154 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x156 (six : SixAt25) (seven : SevenAt29) : ManyGap 156 28 59391382800552428141581464796 :=
  advance (k:=25) (by decide) (bound28x155 six seven) (bound27x155 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x157 (six : SixAt25) (seven : SevenAt29) : ManyGap 157 28 66012291039758715808150606018 :=
  advance (k:=25) (by decide) (bound28x156 six seven) (bound27x156 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x158 (six : SixAt25) (seven : SevenAt29) : ManyGap 158 28 73116365252196983682420071814 :=
  advance (k:=25) (by decide) (bound28x157 six seven) (bound27x157 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x159 (six : SixAt25) (seven : SevenAt29) : ManyGap 159 28 80693209282910029244202248263 :=
  advance (k:=25) (by decide) (bound28x158 six seven) (bound27x158 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x160 (six : SixAt25) (seven : SevenAt29) : ManyGap 160 28 88721615594257633818305564173 :=
  advance (k:=25) (by decide) (bound28x159 six seven) (bound27x159 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x161 (six : SixAt25) (seven : SevenAt29) : ManyGap 161 28 97167330628622161784105755605 :=
  advance (k:=25) (by decide) (bound28x160 six seven) (bound27x160 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x162 (six : SixAt25) (seven : SevenAt29) : ManyGap 162 28 105980383386814953939646750523 :=
  advance (k:=25) (by decide) (bound28x161 six seven) (bound27x161 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x163 (six : SixAt25) (seven : SevenAt29) : ManyGap 163 28 115091896663576301884967765469 :=
  advance (k:=25) (by decide) (bound28x162 six seven) (bound27x162 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x164 (six : SixAt25) (seven : SevenAt29) : ManyGap 164 28 124413606860384334760677646204 :=
  advance (k:=25) (by decide) (bound28x163 six seven) (bound27x163 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x165 (six : SixAt25) (seven : SevenAt29) : ManyGap 165 28 133838767246771068498114078489 :=
  advance (k:=25) (by decide) (bound28x164 six seven) (bound27x164 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x166 (six : SixAt25) (seven : SevenAt29) : ManyGap 166 28 143238479301775704838640581685 :=
  advance (k:=25) (by decide) (bound28x165 six seven) (bound27x165 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x167 (six : SixAt25) (seven : SevenAt29) : ManyGap 167 28 152457335223011131299903437953 :=
  advance (k:=25) (by decide) (bound28x166 six seven) (bound27x166 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x168 (six : SixAt25) (seven : SevenAt29) : ManyGap 168 28 161308249523829781303078294854 :=
  advance (k:=25) (by decide) (bound28x167 six seven) (bound27x167 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x169 (six : SixAt25) (seven : SevenAt29) : ManyGap 169 28 169566337266701698422002798349 :=
  advance (k:=25) (by decide) (bound28x168 six seven) (bound27x168 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x170 (six : SixAt25) (seven : SevenAt29) : ManyGap 170 28 176961672915988556460994293999 :=
  advance (k:=25) (by decide) (bound28x169 six seven) (bound27x169 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x171 (six : SixAt25) (seven : SevenAt29) : ManyGap 171 28 183221114147711915561037158218 :=
  advance (k:=25) (by decide) (bound28x170 six seven) (bound27x170 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x172 (six : SixAt25) (seven : SevenAt29) : ManyGap 172 28 188110174079097732432721027806 :=
  advance (k:=25) (by decide) (bound28x171 six seven) (bound27x171 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x173 (six : SixAt25) (seven : SevenAt29) : ManyGap 173 28 191348375715805696758820002363 :=
  advance (k:=25) (by decide) (bound28x172 six seven) (bound27x172 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x174 (six : SixAt25) (seven : SevenAt29) : ManyGap 174 28 192600697631463440321840435089 :=
  advance (k:=25) (by decide) (bound28x173 six seven) (bound27x173 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x175 (six : SixAt25) (seven : SevenAt29) : ManyGap 175 28 191467513683473708292894033984 :=
  advance (k:=25) (by decide) (bound28x174 six seven) (bound27x174 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x176 (six : SixAt25) (seven : SevenAt29) : ManyGap 176 28 187472776387166774384252881848 :=
  advance (k:=25) (by decide) (bound28x175 six seven) (bound27x175 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x177 (six : SixAt25) (seven : SevenAt29) : ManyGap 177 28 180050154353494121270053445281 :=
  improve (k:=25) (by decide) (by decide) (bound28x176 six seven) (bound27x176 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x178 (six : SixAt25) (seven : SevenAt29) : ManyGap 178 28 169089027811250208401482191252 :=
  improve (k:=25) (by decide) (by decide) (bound28x177 six seven) (bound27x177 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x179 (six : SixAt25) (seven : SevenAt29) : ManyGap 179 28 155894904058550124998361660550 :=
  improve (k:=25) (by decide) (by decide) (bound28x178 six seven) (bound27x178 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x180 (six : SixAt25) (seven : SevenAt29) : ManyGap 180 28 140034639303638240850849927848 :=
  improve (k:=25) (by decide) (by decide) (bound28x179 six seven) (range27 six seven 179 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x181 (six : SixAt25) (seven : SevenAt29) : ManyGap 181 28 120995223959218567134332953146 :=
  improve (k:=25) (by decide) (by decide) (bound28x180 six seven) (range27 six seven 180 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x182 (six : SixAt25) (seven : SevenAt29) : ManyGap 182 28 98169809931368314621313177692 :=
  improve (k:=25) (by decide) (by decide) (bound28x181 six seven) (range27 six seven 181 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x183 (six : SixAt25) (seven : SevenAt29) : ManyGap 183 28 70841423068091821816609228814 :=
  improve (k:=25) (by decide) (by decide) (bound28x182 six seven) (range27 six seven 182 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x184 (six : SixAt25) (seven : SevenAt29) : ManyGap 184 28 38163998421760807894305969936 :=
  improve (k:=25) (by decide) (by decide) (bound28x183 six seven) (range27 six seven 183 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x185 (six : SixAt25) (seven : SevenAt29) : ManyGap 185 28 16136121 :=
  improve (k:=25) (by decide) (by decide) (bound28x184 six seven) (range27 six seven 184 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem bound28x186 (six : SixAt25) (seven : SevenAt29) : ManyGap 186 28 186 :=
  advance (k:=25) (by decide) (bound28x185 six seven) (range27 six seven 185 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem range28 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 186, ManyGap n 28 186 :=
  many_up (k:=25) (by decide) (by decide) (bound28x186 six seven)
    (fun j hj => single27 six seven j (by omega))

theorem ready28 (six : SixAt25) (seven : SevenAt29) (hn : 183 ≤ n) :
    ∃ d, ManyGap n 28 d ∧ d ≤ (n-32).choose 26 := by
  by_cases e183 : n = 183
  · subst n
    exact ⟨_,(bound28x183 six seven),by decide +kernel⟩
  by_cases e184 : n = 184
  · subst n
    exact ⟨_,(bound28x184 six seven),by decide +kernel⟩
  by_cases e185 : n = 185
  · subst n
    exact ⟨_,(bound28x185 six seven),by decide +kernel⟩
  have hm : 186 ≤ n := by omega
  exact ⟨_,range28 six seven n hm,
    Nat.le_trans (by decide +kernel : 186 ≤ Nat.choose 154 26)
      (Nat.choose_le_choose 26 (Nat.sub_le_sub_right hm 32))⟩

theorem single28 (six : SixAt25) (seven : SevenAt29) :
    ∀ n ≥ 183, Omit n 28 31 1 := by
  intro n hn
  obtain ⟨d,h,c⟩ := ready28 six seven hn
  exact ceiling_of_many (k:=27) (by omega) le_rfl h c

theorem restricted28 (six : SixAt25) (seven : SevenAt29)
    (hn : 183 ≤ n) : MixedResult n 28 := by
  obtain ⟨d,h,c⟩ := ready28 six seven hn
  exact mixed_of_many (k:=27) (by decide) (by omega) le_rfl h c

theorem loss28x177 (six : SixAt25) (seven : SevenAt29) : Margin 177 28 49318828411330018359161129119 :=
  margin_of_many (k:=27) (by decide) (bound28x177 six seven) (by decide +kernel) (by decide +kernel)

theorem loss28x178 (six : SixAt25) (seven : SevenAt29) : Margin 178 28 111589663814838059572533562508 :=
  margin_of_many (k:=27) (by decide) (bound28x178 six seven) (by decide +kernel) (by decide +kernel)

theorem loss28x179 (six : SixAt25) (seven : SevenAt29) : Margin 179 28 187054622971046184189040033450 :=
  margin_of_many (k:=27) (by decide) (bound28x179 six seven) (by decide +kernel) (by decide +kernel)

theorem loss28x180 (six : SixAt25) (seven : SevenAt29) : Margin 180 28 278379846882166192953058237272 :=
  margin_of_many (k:=27) (by decide) (bound28x180 six seven) (by decide +kernel) (by decide +kernel)

theorem loss28x181 (six : SixAt25) (seven : SevenAt29) : Margin 181 28 388744486137705875433593415974 :=
  margin_of_many (k:=27) (by decide) (bound28x181 six seven) (by decide +kernel) (by decide +kernel)

theorem loss28x182 (six : SixAt25) (seven : SevenAt29) : Margin 182 28 521934539421095810427148370308 :=
  margin_of_many (k:=27) (by decide) (bound28x182 six seven) (by decide +kernel) (by decide +kernel)

theorem ordinary28 (six : SixAt25) (seven : SevenAt29)
    (hn : 177 ≤ n) : StarResult n 28 := by
  by_cases e177 : n = 177
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss28x177 six seven)
  by_cases e178 : n = 178
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss28x178 six seven)
  by_cases e179 : n = 179
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss28x179 six seven)
  by_cases e180 : n = 180
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss28x180 six seven)
  by_cases e181 : n = 181
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss28x181 six seven)
  by_cases e182 : n = 182
  · subst n
    exact stars_of_margin (by decide) (by decide) (loss28x182 six seven)
  have hm : 183 ≤ n := by omega
  exact stars_of_mixed (k:=27) (restricted28 six seven hm) hm (by decide +kernel)

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.ordinary28
#print axioms Erdos1020.Exterior.restricted28
