import JohnsonShadow
namespace EMC.FourCover
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Strong (s : Stats) :=
  22*s.sumX + 7*s.sumY - 516*s.n + 15*(s.y45 - s.x4) ≤ 8*s.x5 ∧
  s.x4 ≤ 3*s.n ∧ 0 ≤ s.holes

theorem finite_strong : patterns.all (fun r => decide (Strong (top r))) = true := by decide +kernel

theorem sampled_strong {s : Stats} (h : Stats.Sample s) : Strong s := by
  induction h with
  | one r hr => exact of_decide_eq_true (List.all_eq_true.mp finite_strong r ((mem_patterns r).mpr hr))
  | join _ _ a b =>
    simp only [Strong,Stats.plus,Stats.sumX,Stats.sumY] at *
    omega

theorem observed_strong {s t : Stats} (h : Stats.Sample t) (real : Stats.Below s t) : Strong s := by
  have ht := sampled_strong h
  cases real
  simp only [Strong,Stats.sumX,Stats.sumY] at ht ⊢
  omega

theorem strong_account {G : Family} (sh : Shifted G) (nf : NoFour G)
    (cov : Covers G (first 5)) :
    154 * ((card G : Int) - 8031231) +
      15 * (22 * (Trace.pair G 3 4 : Int) - 7 * Trace.single G 3) ≤ 56 * (Trace.single G 4 : Int) ∧
    Trace.single G 3 ≤ 888030 := by
  obtain ⟨t,st,obs⟩ := Draw.whole_sample sh nf
  have m := Draw.exact_marginals G
  let s := Draw.aggregate G Draw.population
  have hn : 0 < s.n := (Stats.observed st obs).2.1
  have test : Strong s := observed_strong st obs
  have count : s.Accounting (card G) := Trace.accounting cov m
  have fifth : 1184040*s.x5 = 4*s.n*(Trace.single G 4 : Int) := m.x5
  have sx : 1184040*s.x4 = 4*s.n*(Trace.single G 3 : Int) := m.x4
  have sy : 376740*s.y45 = 4*s.n*(Trace.pair G 3 4 : Int) := m.y45
  unfold Strong at test
  unfold Stats.Accounting at count
  rw [Int.mul_assoc 4] at sx sy fifth
  rw [Int.mul_assoc 4000,Int.mul_sub s.n] at count
  constructor
  · apply Int.le_of_mul_le_mul_left (a:=s.n) _ hn
    simp only [Int.mul_add,Int.mul_sub]
    rw [Int.mul_left_comm s.n 154,Int.mul_left_comm s.n 154,Int.mul_left_comm s.n 15,Int.mul_left_comm s.n 15,Int.mul_left_comm s.n 22,
      Int.mul_left_comm s.n 7,Int.mul_left_comm s.n 56]
    omega
  · have h : s.n * (Trace.single G 3 : Int) ≤ s.n * 888030 := by omega
    have := Int.le_of_mul_le_mul_left h hn
    omega

theorem gain_limit {m x y z : Int} (cost : 154 * (m-8031231) + 15 * (22*y-7*x) ≤ 56*z)
    (cap : x ≤ 888030) (lower : 296010 ≤ x)
    (expansion : 609 * 1184040 * x - 616 * x * x ≤ 441 * 1184040 * (22*y-7*x)) :
    11*m + 317154 ≤ 11*8031231 + 4*z := by
  have prod := Int.mul_nonneg (show 0 ≤ x - 296010 by omega)
    (show 0 ≤ 888030 - x by omega)
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc] at prod expansion
  omega

theorem small_single {G : Family} (sh : Shifted G) (nf : NoFour G)
    (cov : Covers G (first 5)) (ext : 2 ≤ misses G (first 3))
    (small : Trace.single G 3 < 568340) : card G + 62001 ≤ 8031231 := by
  obtain ⟨t,st,obs⟩ := Draw.whole_sample sh nf
  have h := Draw.exact_marginals G
  let s := Draw.aggregate G Draw.population
  have hn : 0 < s.n := (Stats.observed st obs).2.1
  have model : Model G s t := by
    refine ⟨st,obs,Trace.accounting cov h,Trace.exterior cov h,?_,?_,?_,?_,
      Trace.dummy_counts sh h⟩
    · exact Draw.spectral (fun a => G (3::a))
    · rw [show s.m = _ from middle_total sh]
      exact Draw.spectral (fun a => G (0::a) && !(G (3::a)))
    · exact Trace.drop_row hn h.x1 h.y13 (Trace.drop_bound sh (i:=0) (j:=2) (by decide) (by decide))
    · exact Trace.drop_row hn h.x3 h.y35 (Trace.drop_bound sh (i:=2) (j:=4) (by decide) (by decide))
  have holes := hole_row model (Witness.two sh nf ext)
  refine Stats.deficit model.sample model.realized
    ⟨model.momentK,model.momentM,holes,model.drop13,model.drop35,?_⟩ model.count
  intro hi _
  have sx : 1184040*s.x4 = 4*s.n*(Trace.single G 3 : Int) := h.x4
  have lt := Int.mul_le_mul_of_nonneg_left (show (Trace.single G 3 : Int) ≤ 568339 by omega)
    (show 0 ≤ 4*s.n by omega)
  omega

theorem five_gain {G : Family} (sh : Shifted G) (nf : NoFour G)
    (cov : Covers G (first 5)) (ext : 0 < misses G (first 3)) :
    11*card G + 317154 ≤ 11*8031231 + 4*Trace.single G 4 := by
  have id := missing_identity G
  by_cases one : misses G (first 3) = 1
  · have := Witness.one sh nf ext
    omega
  by_cases small : Trace.single G 3 < 568340
  · have := small_single sh nf cov (by omega) small
    omega
  obtain ⟨cost,cap⟩ := strong_account sh nf cov
  have gain := gain_limit cost (by omega) (by omega) (Johnson.gap sh)
  omega

theorem shifted_four_gain {G : Family} (sh : Shifted G) (nf : NoFour G)
    (cov : Covers G (first 4)) (ext : 0 < misses G (first 3)) :
    card G + 28833 ≤ 8031231 := by
  have h := five_gain sh nf (Move.first_four_five cov) ext
  rw [absent_fifth cov] at h
  omega

theorem shifted_mixed {G : Family} (sh : Shifted G) (nf : NoFour G)
    (ext : 0 < misses G (first 3)) :
    11*card G + 317154 ≤ 11*8031231 + 4*misses G (first 4) + 7*misses G (first 5) := by
  by_cases one : misses G (first 3) = 1
  · have := Witness.one sh nf ext
    have := missing_identity G
    omega
  have gain := five_gain (cut_shifted sh) (cut_noFour nf) (cut_cover G)
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) (survive sh (by omega)))
  have split := cut_card G
  have single : Trace.single (cut G) 4 = Trace.single G 4 := by
    have h : first 5 4 = true := by decide
    simp [Trace.single,Trace.sectionCount,cut,Star,avoids,h]
  have first4 : (points.filter fun x => !(first 4 x)) = 4::Trace.tail := by decide +kernel
  have first5 : (points.filter fun x => !(first 5 x)) = Trace.tail := by decide +kernel
  have id : misses G (first 4) = misses G (first 5) + Trace.single G 4 := by
    rw [Trace.miss_count G 4,Trace.miss_count G 5,first4,first5,Trace.split G [] _ _ 7]
    rfl
  omega

end EMC.FourCover
