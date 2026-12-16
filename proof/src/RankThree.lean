import LowerRanks
/-! An independent proof at rank three. At each internal node, one of
four explicit disjoint triples is absent. The leaves count all surviving
triples by the coordinate order. The search does not enter the proof. -/
namespace EMC.General
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n r : Nat}

def survivors (n r : Nat) (L : List (E n)) :=
  ((edges n r).filter (fun a => L.all fun e => !(before e a))).length

def Exclusions (r : Nat) (F : Fam n) (L : List (E n)) :=
  ∀ e ∈ L, e ∈ edges n r ∧ F e ≠ true

theorem leaf {F : Fam n} (sh : Shifted r F) {L : List (E n)} (abs : Exclusions r F L)
    (cnt : survivors n r L ≤ B n r) : size r F ≤ B n r := by
  apply Nat.le_trans _ cnt
  apply (compare_filters _ F _ ?_).1
  intro a ha fa
  apply List.all_eq_true.mpr
  intro e he
  obtain ⟨ve,no⟩ := abs e he
  have h : before e a ≠ true := fun h => no (sh _ _ ve ⟨ha,fa⟩ ((before_spec _ _).mp h))
  simp [h]

theorem branch {F : Fam n} (nf : Free r F) {L : List (E n)} (abs : Exclusions r F L)
    (a b c d : E n) (ha : a ∈ edges n r) (hb : b ∈ edges n r)
    (hc : c ∈ edges n r) (hd : d ∈ edges n r)
    (ab : Apart a b) (ac : Apart a c) (ad : Apart a d)
    (bc : Apart b c) (bd : Apart b d) (cd : Apart c d)
    (ca : Exclusions r F (a::L) → size r F ≤ B n r)
    (cb : Exclusions r F (b::L) → size r F ≤ B n r)
    (cc : Exclusions r F (c::L) → size r F ≤ B n r)
    (cD : Exclusions r F (d::L) → size r F ≤ B n r) : size r F ≤ B n r := by
  have add {e : E n} (ve : e ∈ edges n r) (no : F e ≠ true) : Exclusions r F (e::L) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨ve,no⟩
    · exact abs _ h
  by_cases ma : F a = true
  · by_cases mb : F b = true
    · by_cases mc : F c = true
      · by_cases md : F d = true
        · exact False.elim (nf _ _ _ _ ⟨ha,ma⟩ ⟨hb,mb⟩ ⟨hc,mc⟩ ⟨hd,md⟩ ab ac ad bc bd cd)
        · exact cD (add hd md)
      · exact cc (add hc mc)
    · exact cb (add hb mb)
  · exact ca (add ha ma)

theorem triple_base : ShiftedUpper 13 3 := by
  intro F sh nf
  have root : Exclusions 3 F [] := by intro e he; contradiction
  apply branch nf root [0,4,11] [1,7,9] [2,5,10] [3,6,8]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
  · intro h1
    apply branch nf h1 [0,1,11] [2,5,10] [3,7,9] [4,6,8]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
    · intro h2
      exact leaf sh h2 (by decide +kernel)
    · intro h2
      exact leaf sh h2 (by decide +kernel)
    · intro h2
      exact leaf sh h2 (by decide +kernel)
    · intro h2
      exact leaf sh h2 (by decide +kernel)
  · intro h1
    apply branch nf h1 [0,7,9] [1,4,11] [2,5,10] [3,6,8]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
    · intro h2
      apply branch nf h2 [0,7,8] [1,4,11] [2,6,9] [3,5,10]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
    · intro h2
      exact leaf sh h2 (by decide +kernel)
    · intro h2
      exact leaf sh h2 (by decide +kernel)
    · intro h2
      exact leaf sh h2 (by decide +kernel)
  · intro h1
    apply branch nf h1 [0,7,11] [1,4,10] [2,5,9] [3,6,8]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
    · intro h2
      apply branch nf h2 [0,2,11] [1,3,10] [4,6,8] [5,7,9]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
    · intro h2
      exact leaf sh h2 (by decide +kernel)
    · intro h2
      apply branch nf h2 [0,9,11] [1,6,10] [2,4,8] [3,5,7]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
    · intro h2
      apply branch nf h2 [0,8,10] [1,9,11] [2,5,7] [3,4,6]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
  · intro h1
    apply branch nf h1 [0,8,11] [1,6,10] [2,5,9] [3,4,7]
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
    · intro h2
      apply branch nf h2 [0,7,9] [1,6,10] [2,5,11] [3,4,8]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
    · intro h2
      exact leaf sh h2 (by decide +kernel)
    · intro h2
      exact leaf sh h2 (by decide +kernel)
    · intro h2
      apply branch nf h2 [0,8,11] [1,7,10] [2,6,9] [3,4,5]
        (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart]) (by simp [Apart])
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)
      · intro h3
        exact leaf sh h3 (by decide +kernel)

end EMC.General
