import CriticalCases
import Nested

/-! Any violation of the 474-edge deficit has to pass all these tests. -/
namespace EMC.General.Critical
open FourCover
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

theorem eight_link {G : Fam 33} (nf : Free 8 G) (small : size 7 (link G) ≤ 142032) :
    size 8 G ≤ 8030757 := by
  have b := partition_bound (deletion_free (r:=7) (n:=32) nf)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [show binom 32 (7+1) = 10518300 by decide +kernel] at b
  rw [size_split G 7]
  omega

theorem gap_nested {F : Family} (nf : NoFour F) (nc : ¬Covered F)
    (T : Mask) (ht : maskSize T = 4) (x : Point) (hx : T x ≠ true)
    (near : 4*misses F T + 7*misses F (Move.plusPoint T x) ≤ 311950) :
    card F ≤ 8030757 := by
  have h := mixed nf nc T ht x hx
  omega

theorem gap_four {F : Family} (nf : NoFour F) (nc : ¬Covered F)
    {T : Mask} (ht : maskSize T = 4) (near : misses F T ≤ 28359) :
    card F ≤ 8030757 := by
  have h := FourCover.quantitative nf nc ht
  omega

structure Candidate8 (G : Family) : Prop where
  shifted : EMC.Shifted G
  free : NoFour G
  exteriorCount : 224335 ≤ misses G (first 3)
  fourth : 28360 ≤ misses G (first 4)
  nested : 311951 ≤ 4*misses G (first 4) + 7*misses G (first 5)
  tail : 387190 ≤ tailCount 8 G
  last : 142033 ≤ size 7 (link G)
  absent : G Z8 = false
  singleton : 61527 < misses G (first 5) ∨ 568340 ≤ Trace.single G 3

theorem candidate8 {G : Family} (sh : EMC.Shifted G) (nf : NoFour G)
    (ext : 0 < misses G (first 3)) (big : 8030757 < card G) : Candidate8 G := by
  have id := missing_identity G
  have two : 2 ≤ misses G (first 3) := by
    have := Witness.one sh nf ext
    omega
  have h := Witness.two sh nf two
  have d := shifted_mixed sh nf ext
  have hp : (points.filter fun x => !(first 4 x)) = 4::Trace.tail := by decide +kernel
  have hq : (points.filter fun x => !(first 5 x)) = Trace.tail := by decide +kernel
  have eq : misses G (first 4) = misses G (first 5) + Trace.single G 4 := by
    rw [Trace.miss_count G 4,Trace.miss_count G 5,hp,hq,Trace.split G [] _ _ 7]
    rfl
  have large : 8030757 < size 8 G := big
  refine ⟨sh,nf,by omega,by omega,by omega,?_,?_,?_,?_⟩
  · exact Nat.lt_of_not_ge (fun low => Nat.not_le_of_lt large (eight_tail nf low))
  · exact Nat.lt_of_not_ge (fun low => Nat.not_le_of_lt large (eight_link nf low))
  · have earlier (a b : Edge) : Earlier a b → EMC.Earlier a b := by
      induction a generalizing b with
      | nil => cases b <;> simp [Earlier,EMC.Earlier]
      | cons x a ih =>
        cases b <;> simp [Earlier,EMC.Earlier]
        exact fun h k => ⟨h,ih _ k⟩
    have gen : Shifted 8 G := fun a b ha mb e => sh a b ha mb (earlier a b e)
    cases y : G Z8 with
    | false => rfl
    | true => have := eight_clique gen nf y; omega
  · by_cases s : Trace.single G 3 < 568340
    · have eq3 : Trace.single (cut G) 3 = Trace.single G 3 := by
        have h : first 5 3 = true := by decide
        simp [Trace.single,Trace.sectionCount,cut,Star,avoids,h]
      have l := small_single (cut_shifted sh) (cut_noFour nf) (cut_cover G) (survive sh two)
        (by rw [eq3]; exact s)
      have := cut_card G
      omega
    · omega

theorem gap_iff :
    (∀ G : Family, EMC.Shifted G → NoFour G → 0 < misses G (first 3) → card G ≤ 8030757) ↔
    (∀ G : Family, Candidate8 G → card G ≤ 8030757) := by
  constructor
  · intro h G c
    exact h G c.shifted c.free (Nat.lt_of_lt_of_le (by decide) c.exteriorCount)
  intro h G sh nf ext
  exact Nat.le_of_not_gt (fun big => Nat.not_le_of_lt big (h G (candidate8 sh nf ext big)))

end EMC.General.Critical
