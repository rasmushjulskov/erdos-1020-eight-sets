import ExteriorInputs
import PriceSteps

/-!
Numerical applications of the three-case recurrence. Each line gives an
inequality for every shifted family of the indicated rank and population.
The three scalar conditions on each step are reduced in Lean's kernel.
-/
namespace Erdos1020.Exterior
open Four Four.Next EMC.U.Projection.Concrete.FromFinset
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : ℕ}

theorem four_single : ∀ n ≥ 20, Omit n 4 7 1 := first_4

/- Rank 5. -/

theorem pair5_22 : ManyGap 22 5 912 :=
  advance (k:=2) (by decide) (five_start) (four 21 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair5_23 : ManyGap 23 5 875 :=
  advance (k:=2) (by decide) (pair5_22) (four 22 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair5_24 : ManyGap 24 5 823 :=
  advance (k:=2) (by decide) (pair5_23) (four 23 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair5_25 : ManyGap 25 5 755 :=
  advance (k:=2) (by decide) (pair5_24) (four 24 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair5_26 : ManyGap 26 5 670 :=
  advance (k:=2) (by decide) (pair5_25) (four 25 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair5_27 : ManyGap 27 5 567 :=
  advance (k:=2) (by decide) (pair5_26) (four 26 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair5_28 : ManyGap 28 5 445 :=
  advance (k:=2) (by decide) (pair5_27) (four 27 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair5_29 : ManyGap 29 5 303 :=
  advance (k:=2) (by decide) (pair5_28) (four 28 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair5_30 : ManyGap 30 5 140 :=
  advance (k:=2) (by decide) (pair5_29) (four 29 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair5_31 : ManyGap 31 5 31 :=
  advance (k:=2) (by decide) (pair5_30) (four 30 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem five_later : ∀ n ≥ 31, ManyGap n 5 31 :=
  many_up (k:=2) (by decide) (by decide) (pair5_31)
    (fun j hj => four_single j (by omega))

theorem five_single : ∀ n ≥ 31, Omit n 5 8 1 := by
  intro n hn
  have hm : 31 ≤ n := by omega
  exact ceiling_of_many (k:=4) (by omega) hm (five_later n hm) (by decide +kernel)

/- Rank 6. -/

theorem pair6_26 (six : SixAt25) : ManyGap 26 6 4283 :=
  advance (k:=3) (by decide) (six_start six) (pair5_25)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair6_27 (six : SixAt25) : ManyGap 27 6 4153 :=
  advance (k:=3) (by decide) (pair6_26 six) (pair5_26)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair6_28 (six : SixAt25) : ManyGap 28 6 3768 :=
  advance (k:=3) (by decide) (pair6_27 six) (pair5_27)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair6_29 (six : SixAt25) : ManyGap 29 6 3091 :=
  advance (k:=3) (by decide) (pair6_28 six) (pair5_28)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair6_30 (six : SixAt25) : ManyGap 30 6 2123 :=
  advance (k:=3) (by decide) (pair6_29 six) (pair5_29)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair6_31 (six : SixAt25) : ManyGap 31 6 984 :=
  advance (k:=3) (by decide) (pair6_30 six) (pair5_30)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair6_32 (six : SixAt25) : ManyGap 32 6 32 :=
  advance (k:=3) (by decide) (pair6_31 six) (pair5_31)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem six_later (six : SixAt25) : ∀ n ≥ 32, ManyGap n 6 32 :=
  many_up (k:=3) (by decide) (by decide) (pair6_32 six)
    (fun j hj => five_single j (by omega))

theorem six_single (six : SixAt25) : ∀ n ≥ 32, Omit n 6 9 1 := by
  intro n hn
  have hm : 32 ≤ n := by omega
  exact ceiling_of_many (k:=5) (by omega) hm (six_later six n hm) (by decide +kernel)

/- Rank 7. -/

theorem pair7_30 (six : SixAt25) (seven : SevenAt29) : ManyGap 30 7 34099 :=
  advance (k:=4) (by decide) (seven_start six seven) (pair6_29 six)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair7_31 (six : SixAt25) (seven : SevenAt29) : ManyGap 31 7 30408 :=
  advance (k:=4) (by decide) (pair7_30 six seven) (pair6_30 six)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair7_32 (six : SixAt25) (seven : SevenAt29) : ManyGap 32 7 24267 :=
  improve (k:=4) (by decide) (by decide) (pair7_31 six seven) (pair6_31 six)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair7_33 (six : SixAt25) (seven : SevenAt29) : ManyGap 33 7 15654 :=
  improve (k:=4) (by decide) (by decide) (pair7_32 six seven) (pair6_32 six)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair7_34 (six : SixAt25) (seven : SevenAt29) : ManyGap 34 7 5476 :=
  advance_by (k:=4) (by decide) (pair7_33 six seven) (six_later six 33 (by decide))
    (m:=5475) (cost:=60078) (by decide) (fun g w => Block.mixed_33_7_4_3 g w)
    (by decide +kernel) (by decide +kernel)

theorem pair7_35 (six : SixAt25) (seven : SevenAt29) : ManyGap 35 7 35 :=
  advance (k:=4) (by decide) (pair7_34 six seven) (six_later six 34 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem seven_later (six : SixAt25) (seven : SevenAt29) : ∀ n ≥ 35, ManyGap n 7 35 :=
  many_up (k:=4) (by decide) (by decide) (pair7_35 six seven)
    (fun j hj => six_single six j (by omega))

theorem seven_single (six : SixAt25) (seven : SevenAt29) : ∀ n ≥ 34, Omit n 7 10 1 := by
  intro n hn
  by_cases h34 : n = 34
  · subst n
    exact ceiling_of_many (k:=6) (by decide) le_rfl (pair7_34 six seven) (by decide +kernel)
  have hm : 35 ≤ n := by omega
  exact ceiling_of_many (k:=6) (by omega) hm (seven_later six seven n hm) (by decide +kernel)

/- Rank 8. -/

theorem pair8_34 (six : SixAt25) (seven : SevenAt29) : ManyGap 34 8 207669 :=
  improve (k:=5) (by decide) (by decide) (eight_start six seven) (pair7_33 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair8_35 (six : SixAt25) (seven : SevenAt29) : ManyGap 35 8 172181 :=
  improve (k:=5) (by decide) (by decide) (pair8_34 six seven) (pair7_34 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair8_36 (six : SixAt25) (seven : SevenAt29) : ManyGap 36 8 120857 :=
  improve (k:=5) (by decide) (by decide) (pair8_35 six seven) (pair7_35 six seven)
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair8_37 (six : SixAt25) (seven : SevenAt29) : ManyGap 37 8 57136 :=
  improve (k:=5) (by decide) (by decide) (pair8_36 six seven) (seven_later six seven 36 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair8_38 (six : SixAt25) (seven : SevenAt29) : ManyGap 38 8 4007 :=
  advance (k:=5) (by decide) (pair8_37 six seven) (seven_later six seven 37 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem pair8_39 (six : SixAt25) (seven : SevenAt29) : ManyGap 39 8 39 :=
  advance (k:=5) (by decide) (pair8_38 six seven) (seven_later six seven 38 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)

theorem eight_later (six : SixAt25) (seven : SevenAt29) : ∀ n ≥ 39, ManyGap n 8 39 :=
  many_up (k:=5) (by decide) (by decide) (pair8_39 six seven)
    (fun j hj => seven_single six seven j (by omega))

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.pair8_37
#print axioms Erdos1020.Exterior.eight_later
