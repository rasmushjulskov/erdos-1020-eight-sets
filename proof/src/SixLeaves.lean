import Erdos1020

/-! The 33-point interface uses the original EMC predicates everywhere.
The six fields are outstanding mathematical inequalities, one per file.
They are stated BEFORE integer rounding. The signed constants T + J
are the proposed row total and residual from the two supplied checks. -/
namespace EMC.Leaves
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- Archive labels are one-based. EMC labels are zero-based. -/
def P : Edge := [6,10,11,15,19,20,22,26]
def Q : Edge := [6,8,9,12,15,18,22,29]

theorem literals : P ∈ allEdges ∧ Q ∈ allEdges ∧ avoids (first 3) P = true ∧
    avoids (first 3) Q = true := by
  rw [allEdges,mem_picks,mem_picks]
  decide +kernel

def block (x : Point) : Nat := if x.val < 3 then x.val else 3 + (x.val - 3) / 4
def profile (a : Edge) : List Nat :=
  (List.range 11).map fun i => (a.filter fun x => block x == i).length

def pivot2827 : List Nat := [0,0,0,1,1,1,1,2,1,1,0]
def pivot3131 : List Nat := [0,0,0,1,2,1,1,1,1,1,0]
def fiber (p : List Nat) := allEdges.filter fun a => profile a == p
def missingOn (F : Family) (p : List Nat) := ((fiber p).filter fun a => !(F a)).length
def Low (F : Family) (p : List Nat) (x : Nat) :=
  100 * missingOn F p ≤ x * (fiber p).length
def High (F : Family) (p : List Nat) (x : Nat) :=
  x * (fiber p).length ≤ 100 * missingOn F p

def Exterior (F : Family) : Prop := 0 < misses F (first 3)
def MissingBound (F : Family) (T J : Int) : Prop :=
  T + J ≤ 100000000000 * (((allEdges.filter fun a => !(F a)).length : Nat) : Int)

/-- Only P1 uses emc8-followup. Q0 and Q1 use emc8-P-absent.
Only Q0 and Q1 require the extra hypothesis of an exterior. -/
structure Six : Prop where
  p1High : ∀ F, Shifted F → NoFour F → F P = true → High F pivot2827 46 →
    MissingBound F 585578350112481626 897767274234667
  p1Low : ∀ F, Shifted F → NoFour F → F P = true → Low F pivot2827 46 →
    MissingBound F 586520208307193707 (-240286103091888)
  q0High : ∀ F, Shifted F → NoFour F → Exterior F → F P = false → F Q = false →
    High F pivot3131 67 → MissingBound F 553425446482881955 32013881505405349
  q0Low : ∀ F, Shifted F → NoFour F → Exterior F → F P = false → F Q = false →
    Low F pivot3131 67 → MissingBound F 9942670915030803222 (-9357087321712702335)
  q1High : ∀ F, Shifted F → NoFour F → Exterior F → F P = false → F Q = true →
    High F pivot3131 49 → MissingBound F 560559061995324320 25979920294236149
  q1Low : ∀ F, Shifted F → NoFour F → Exterior F → F P = false → F Q = true →
    Low F pivot3131 49 → MissingBound F 559977775953315720 25362115739920037

theorem round {F : Family} {T J : Int} {u : Nat} (h : MissingBound F T J)
    (test : (13884156 - (u : Int) - 1) * 100000000000 < T + J) : card F ≤ u := by
  have split := complementary allEdges F
  have sz : allEdges.length = 13884156 := by
    rw [allEdges,picks_length,points_length,numerical.1]
  have eq : (allEdges.filter fun a => !(F a)).length = 13884156 - card F := by
    exact (Nat.eq_sub_of_add_eq' (split.trans sz))
  unfold MissingBound at h
  rw [eq] at h
  have le : card F ≤ 13884156 := Nat.le_trans (List.length_filter_le F allEdges) (Nat.le_of_eq sz)
  omega

theorem split (F : Family) (p : List Nat) (x : Nat) : Low F p x ∨ High F p x :=
  Nat.le_total _ _

theorem present (h : Six) {F : Family} (sh : Shifted F) (nf : NoFour F)
    (p : F P = true) : card F ≤ 8021356 := by
  rcases split F pivot2827 46 with lo | hi
  · exact round (h.p1Low F sh nf p lo) (by decide +kernel)
  · have := round (u:=8019394) (h.p1High F sh nf p hi) (by decide +kernel)
    omega

theorem absent (h : Six) {F : Family} (sh : Shifted F) (nf : NoFour F)
    (ext : Exterior F) (p : F P = false) : card F ≤ 8030757 := by
  cases q : F Q with
  | false =>
    rcases split F pivot3131 67 with lo | hi
    · have := round (u:=8028320) (h.q0Low F sh nf ext p q lo) (by decide +kernel)
      omega
    · have := round (u:=8029762) (h.q0High F sh nf ext p q hi) (by decide +kernel)
      omega
  | true =>
    rcases split F pivot3131 49 with lo | hi
    · exact round (h.q1Low F sh nf ext p q lo) (by decide +kernel)
    · have := round (u:=8018766) (h.q1High F sh nf ext p q hi) (by decide +kernel)
      omega

def ShiftedGap : Prop :=
  ∀ F : Family, Shifted F → NoFour F → Exterior F → card F ≤ 8030757

theorem shifted (h : Six) : ShiftedGap := by
  intro F sh nf ext
  cases p : F P with
  | true => have := present h sh nf p; omega
  | false => exact absent h sh nf ext p

/-- Transfer may enlarge the family. It retains an exterior and suffices
for a strict bound on every original family with no triple cover. -/
theorem uncovered (h : ShiftedGap) {F : Family} (nf : NoFour F) (nc : ¬Covered F) :
    card F + 474 ≤ 8031231 := by
  obtain ⟨G,sh,ng,le,_,ext⟩ := Move.transfer nf nc (first 5) (by decide +kernel)
  have := h G sh ng ext
  omega

def Exact33 : Prop := ∀ F : Family, NoFour F →
  card F ≤ 8031231 ∧ (card F = 8031231 ↔ FullStar F)

theorem exact33 (h : ShiftedGap) : Exact33 := by
  intro F nf
  by_cases cov : Covered F
  · exact covered_case cov
  · have := uncovered h nf cov
    exact ⟨by omega, fun _ => by omega, full_card⟩

theorem ofSix (h : Six) : Exact33 := exact33 (shifted h)

end EMC.Leaves
