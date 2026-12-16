import From33
import Pivots

/-! Equivalent checker interface in integral counts. All six constraints
concern bona fide families and integer counts of the physical pivot edges. -/
namespace EMC.Leaves
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Integral : Prop where
  p1High : ∀ F, Shifted F → NoFour F → F P = true →
    11305 ≤ missingOn F pivot2827 → card F ≤ 8019394
  p1Low : ∀ F, Shifted F → NoFour F → F P = true →
    missingOn F pivot2827 ≤ 11304 → card F ≤ 8021356
  q0High : ∀ F, Shifted F → NoFour F → Exterior F → F P = false → F Q = false →
    16466 ≤ missingOn F pivot3131 → card F ≤ 8029762
  q0Low : ∀ F, Shifted F → NoFour F → Exterior F → F P = false → F Q = false →
    missingOn F pivot3131 ≤ 16465 → card F ≤ 8028320
  q1High : ∀ F, Shifted F → NoFour F → Exterior F → F P = false → F Q = true →
    12043 ≤ missingOn F pivot3131 → card F ≤ 8018766
  q1Low : ∀ F, Shifted F → NoFour F → Exterior F → F P = false → F Q = true →
    missingOn F pivot3131 ≤ 12042 → card F ≤ 8030757

theorem scaled {F : Family} {T J : Int} {u : Nat} (h : card F ≤ u)
    (test : T + J ≤ (13884156 - (u : Int)) * 100000000000) : MissingBound F T J := by
  have split := complementary allEdges F
  have sz : allEdges.length = 13884156 := by
    rw [allEdges,picks_length,points_length,numerical.1]
  have eq : (allEdges.filter fun a => !(F a)).length = 13884156 - card F :=
    Nat.eq_sub_of_add_eq' (split.trans sz)
  unfold MissingBound
  rw [eq]
  omega

theorem equivalent : Integral ↔ Six := by
  constructor
  · intro h
    constructor
    · intro F sh nf p m
      exact scaled (h.p1High F sh nf p ((thresholds F).2.1.mp m)) (by decide +kernel)
    · intro F sh nf p m
      exact scaled (h.p1Low F sh nf p ((thresholds F).1.mp m)) (by decide +kernel)
    · intro F sh nf ex p q m
      exact scaled (h.q0High F sh nf ex p q ((thresholds F).2.2.2.1.mp m)) (by decide +kernel)
    · intro F sh nf ex p q m
      exact scaled (h.q0Low F sh nf ex p q ((thresholds F).2.2.1.mp m)) (by decide +kernel)
    · intro F sh nf ex p q m
      exact scaled (h.q1High F sh nf ex p q ((thresholds F).2.2.2.2.2.mp m)) (by decide +kernel)
    · intro F sh nf ex p q m
      exact scaled (h.q1Low F sh nf ex p q ((thresholds F).2.2.2.2.1.mp m)) (by decide +kernel)
  · intro h
    constructor
    · intro F sh nf p m
      exact round (h.p1High F sh nf p ((thresholds F).2.1.mpr m)) (by decide +kernel)
    · intro F sh nf p m
      exact round (h.p1Low F sh nf p ((thresholds F).1.mpr m)) (by decide +kernel)
    · intro F sh nf ex p q m
      exact round (h.q0High F sh nf ex p q ((thresholds F).2.2.2.1.mpr m)) (by decide +kernel)
    · intro F sh nf ex p q m
      exact round (h.q0Low F sh nf ex p q ((thresholds F).2.2.1.mpr m)) (by decide +kernel)
    · intro F sh nf ex p q m
      exact round (h.q1High F sh nf ex p q ((thresholds F).2.2.2.2.2.mpr m)) (by decide +kernel)
    · intro F sh nf ex p q m
      exact round (h.q1Low F sh nf ex p q ((thresholds F).2.2.2.2.1.mpr m)) (by decide +kernel)

theorem all_from_integral (h : Integral) (n : Nat) : Sets.Result n :=
  Sets.conditional (equivalent.mp h) n

end EMC.Leaves
