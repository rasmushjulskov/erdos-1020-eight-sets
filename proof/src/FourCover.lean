import Critical

/-! Four covered eight-set families on 33 points. The rank-seven projection
is unnecessary here. The fourth singleton and the last pair must saturate
the ordinary shadow bound at equality. -/
namespace EMC.FourCover
open Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

abbrev Test (s : Stats) :=
  22*s.sumX + 7*s.sumY - 516*s.n + 7*(s.y45 - s.x4) ≤ 8*s.x5 ∧ 0 ≤ s.holes

theorem finite : patterns.all (fun r => decide (Test (top r))) = true := by decide +kernel

theorem sampled {s : Stats} (h : Stats.Sample s) : Test s := by
  induction h with
  | one r hr => exact of_decide_eq_true (List.all_eq_true.mp finite r ((mem_patterns r).mpr hr))
  | join _ _ a b =>
    simp only [Test,Stats.plus,Stats.sumX,Stats.sumY] at *
    omega

theorem observed {s t : Stats} (h : Stats.Sample t) (real : Stats.Below s t) : Test s := by
  have ht := sampled h
  cases real
  simp only [Test,Stats.sumX,Stats.sumY] at ht ⊢
  omega

theorem absent_fifth {G : Family} (cov : Covers G (first 4)) : Trace.single G 4 = 0 := by
  unfold Trace.single Trace.sectionCount
  rw [List.filter_eq_nil_iff.mpr]
  · rfl
  intro a ha yes
  have sub : (4::Trace.tail).Sublist points := by decide +kernel
  have lo : ∀ x ∈ Trace.tail, first 4 x = false := by decide +kernel
  obtain ⟨sa,la⟩ := (mem_picks _ _ _).mp ha
  have hi : 4 :: a ∈ allEdges :=
    (mem_picks _ _ _).mpr ⟨(sa.cons_cons _).trans sub,by simp [la]⟩
  have av : avoids (first 4) (4::a) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    rcases List.mem_cons.mp hx with rfl|xa
    · decide +kernel
    · simp [lo x (sa.subset xa)]
  have contradiction := cov _ hi yes
  simp [Star,av] at contradiction

theorem shadow_eq {G : Family} (sh : Shifted G) (nf : NoFour G)
    (cov : Covers G (first 4)) (large : 8031231 ≤ card G) :
    22 * Trace.pair G 3 4 ≤ 7 * Trace.single G 3 := by
  obtain ⟨t,st,obs⟩ := Draw.whole_sample sh nf
  have m := Draw.exact_marginals G
  let s := Draw.aggregate G Draw.population
  have hn : 0 < s.n := (Stats.observed st obs).2.1
  have test : Test s := observed st obs
  have count : s.Accounting (card G) := Trace.accounting (Move.first_four_five cov) m
  have fifth : 1184040*s.x5 = 4*s.n*(Trace.single G 4 : Int) := m.x5
  rw [absent_fifth cov,Int.natCast_zero,Int.mul_zero] at fifth
  have nonneg : 0 ≤ 4000*s.n*((card G : Int)-8031231) :=
    Int.mul_nonneg (by omega) (by omega)
  unfold Test at test
  unfold Stats.Accounting at count
  have back : s.y45 ≤ s.x4 := by omega
  have sx : 1184040*s.x4 = 4*s.n*(Trace.single G 3 : Int) := m.x4
  have sy : 376740*s.y45 = 4*s.n*(Trace.pair G 3 4 : Int) := m.y45
  have relation : 4*s.n*(22*(Trace.pair G 3 4 : Int)) ≤ 4*s.n*(7*(Trace.single G 3 : Int)) := by
    rw [Int.mul_left_comm _ 22 _,Int.mul_left_comm _ 7 _,← sx,← sy]
    omega
  have := Int.le_of_mul_le_mul_left relation (by omega)
  omega

def Saturated (G : Family) :=
  ∀ a ∈ picks Trace.tail 7, ∀ b ∈ picks a 6, G (3::4::b) = true → G (3::a) = true

theorem saturation {G : Family} (sh : Shifted G) (nf : NoFour G)
    (cov : Covers G (first 4)) (large : 8031231 ≤ card G) : Saturated G := by
  intro a ha b hb yes
  apply Classical.byContradiction
  intro no
  let f := fun b : Edge => if G (3::4::b) then 1 else 0
  let q := fun a : Edge => if G (3::a) then 1 else 0
  have upper := shadow (show Trace.tail.Nodup by decide +kernel) 6 f
  have sg : Trace.single G 3 = total (picks Trace.tail 7) q := (count _ (fun a => G (3::a))).symm
  have pr : Trace.pair G 3 4 = total (picks Trace.tail 6) f := (count _ (fun b => G (3::4::b))).symm
  have each : ∀ u ∈ picks Trace.tail 7, 7*q u ≤ total (picks u 6) f := by
    intro u hu
    by_cases h : G (3::u) = true
    · have eq : total (picks u 6) f = total (picks u 6) (fun _ => 1) := by
        apply Sampling.congr
        intro v hv
        simp [f,Trace.moved sh (i:=3) (j:=4) (by decide) (by decide) hu hv h]
      rw [eq,const,picks_length,Witness.length_free hu]
      simp only [q,h,↓reduceIte]
      decide +kernel
    · simp [q,h]
  have pos := General.strict (picks a 6) (f:=fun _ => 0) (g:=f)
    (fun _ _ => Nat.zero_le _) hb (by simp [f,yes])
  rw [const,Nat.mul_zero] at pos
  have strict := General.strict (picks Trace.tail 7) (f:=fun u => 7*q u)
    (g:=fun u => total (picks u 6) f) each ha (by simpa [q,no] using pos)
  rw [mul,← sg] at strict
  have lower := shadow_eq sh nf cov large
  rw [pr] at lower
  exact Nat.not_lt_of_le lower (Nat.lt_of_lt_of_le strict upper)

end EMC.FourCover

namespace EMC.FourCover
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def window (i : Nat) : Edge := (Trace.tail.drop i).take 7

def overlap (i : Nat) :=
  window i ∈ picks Trace.tail 7 ∧ window (i+1) ∈ picks Trace.tail 7 ∧
  (window i).tail ∈ picks (window i) 6 ∧ (window i).tail ∈ picks (window (i+1)) 6

theorem neighbors (i : Nat) (lt : i < 21) : overlap i := by
  have check : ∀ j : Fin 21, overlap j.val := by
    simp only [overlap,mem_picks]
    decide +kernel
  exact check ⟨i,lt⟩

theorem fill {G : Family} (sh : Shifted G) (sat : Saturated G)
    (ext : 0 < misses G (first 3)) (i : Nat) (hi : i ≤ 21) : G (3 :: window i) = true := by
  induction i with
  | zero =>
    exact sat _ ((neighbors 0 (by decide)).1) [5,6,7,8,9,10]
      ((mem_picks _ _ _).mpr (by decide +kernel)) (Witness.shifted_A sh ext).2
  | succ i ih =>
    obtain ⟨ha,hb,hc,hd⟩ := neighbors i hi
    exact sat _ hb _ hd (Trace.moved sh (i:=3) (j:=4) (by decide) (by decide) ha hc (ih (by omega)))

theorem shifted_deficit {G : Family} (sh : Shifted G) (nf : NoFour G)
    (cov : Covers G (first 4)) (ext : 0 < misses G (first 3)) : card G < 8031231 := by
  apply Nat.lt_of_not_ge
  intro large
  have filled := fill sh (saturation sh nf cov large) ext
  have member (i : Point) (le : i.val ≤ 3) (j : Nat) (hj : j ≤ 21)
      (legal : (i::window j) ∈ allEdges) : Member G (i::window j) := by
    have pool : (3::Trace.tail).Sublist points := by decide +kernel
    have sub : (window j).Sublist Trace.tail := (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have l : (window j).length = 7 := by
      have n : Trace.tail.length = 28 := by decide +kernel
      rw [window,List.length_take,List.length_drop,n,Nat.min_eq_left (by omega)]
    have valid : 3::window j ∈ allEdges := (mem_picks _ _ _).mpr
      ⟨(sub.cons_cons _).trans pool,by simp [l]⟩
    exact ⟨legal,sh _ _ legal ⟨valid,filled j hj⟩ ⟨le,Trace.earlier_refl _⟩⟩
  have a := member 0 (by decide) 0 (by decide) ((mem_picks _ _ _).mpr (by decide +kernel))
  have b := member 1 (by decide) 7 (by decide) ((mem_picks _ _ _).mpr (by decide +kernel))
  have c := member 2 (by decide) 14 (by decide) ((mem_picks _ _ _).mpr (by decide +kernel))
  have d := member 3 (by decide) 21 (by decide) ((mem_picks _ _ _).mpr (by decide +kernel))
  apply nf _ _ _ _ a b c d <;> unfold DisjointEdges <;> decide +kernel

open Move in
theorem four_deficit {F : Family} (nf : NoFour F) (nc : ¬Covered F)
    {T : Mask} (ht : maskSize T = 4) (cov : Covers F T) : card F < 8031231 := by
  obtain ⟨B,nb,cb,sb,mb⟩ := normalize nf nc T 4 (ht.trans (by decide +kernel))
  have covB := (miss_zero B _).mp (mb.trans ((miss_zero _ _).mpr cov))
  let P := fun G : Family => NoFour G ∧ Covers G (first 4) ∧ Private G ∧ card G = card F
  have start : P B := ⟨nb,covB,private_start covB cb,sb⟩
  obtain ⟨H,⟨nh,ch,ph,sh⟩,closed⟩ := terminal (k:=4) P start (by
    rintro G ⟨ng,cg,pg,sg⟩ i j lo lt
    exact ⟨compress_free i j ng,cover_stays cg lt,private_stays pg lo lt,
      (compress_size i j G).trans sg⟩)
  have larger : card H ≤ card (enlarge H) :=
    (compare_filters allEdges H (enlarge H) (by intro a _ ha; simp [enlarge,ha])).1
  let Q := fun G : Family => NoFour G ∧ Covers G (first 4) ∧ Full G ∧ card F ≤ card G
  have initial : Q (enlarge H) := ⟨safe nh ch ph closed,enlarge_cover ch,
    by intro a _ ha; simp [enlarge,ha],by omega⟩
  obtain ⟨G,⟨ng,cg,fg,sz⟩,st⟩ := terminal (k:=0) Q initial (by
    rintro A ⟨na,ca,fa,sa⟩ i j _ lt
    exact ⟨compress_free i j na,cover_stays ca lt,keep_full fa lt,by rw [compress_size];exact sa⟩)
  exact Nat.lt_of_le_of_lt sz (shifted_deficit (stable st) ng cg (full_exterior fg))

theorem exact33 {F : Family} (nf : NoFour F) {T : Mask} (ht : maskSize T = 4)
    (cov : Covers F T) : card F ≤ 8031231 ∧ (card F = 8031231 ↔ FullStar F) := by
  by_cases c : Covered F
  · exact covered_case c
  have lt := four_deficit nf c ht cov
  exact ⟨by omega,fun _ => by omega,full_card⟩

end EMC.FourCover
