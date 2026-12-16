import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Defs
import Mathlib.Data.Nat.Choose.Basic
import Compact

/-! A bridge from two specialized finite-set statements to the local
rank bounds. The two inputs are the types of Javi López's
StatementCheck.six_restricted at 25 and Four.Article.seven_literal at 29.
The source project uses a different toolchain. This file does not
assume any external declarations or import their proofs. -/
namespace EMC.U.Projection.Concrete.FromFinset
open General.Critical
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : Nat}

def overlaps (F : Finset (Finset (Fin n))) : Prop :=
  ∀ g : Fin 4 → Finset (Fin n), (∀ i, g i ∈ F) →
     ∃ i j : Fin 4, i ≠ j ∧ ∃ p, p ∈ g i ∧ p ∈ g j

def escapes (F : Finset (Finset (Fin n))) : Prop :=
  ∀ C : Finset (Fin n), C.card ≤ 3 → ∃ A ∈ F, ∀ p ∈ A, p ∉ C

def SixAt25 : Prop :=
  IsGreatest {m : Nat | ∃ F : Finset (Finset (Fin 25)),
    (∀ a ∈ F, a.card = 6) ∧ overlaps F ∧ escapes F ∧ F.card = m}
    (if 25 ≤ 25 then 100947 else Nat.choose 25 6 - Nat.choose (25-3) 6 + 1 - Nat.choose (25-9) 5)

def SevenAt29 : Prop :=
  IsGreatest {m : Nat | ∃ F : Finset (Finset (Fin 29)),
    (∀ a ∈ F, a.card = 7) ∧ overlaps F ∧ F.card = m}
    (if 29 < 28 then Nat.choose 29 7 else max (Nat.choose 27 7)
        (Nat.choose 29 7 - Nat.choose (29-3) 7))

def group (a : Sets.Subset n) := (Sets.pointsOf a).toFinset
def groups (xs : List (Sets.Subset n)) := (xs.map group).toFinset
def predicate (a : Finset (Fin n)) : Sets.Subset n := fun i => i ∈ a

theorem point {a : Sets.Subset n} {i : Fin n} : i ∈ group a ↔ a i :=
  List.mem_toFinset.trans (Sets.mem_points _ _)
theorem back (a : Sets.Subset n) : predicate (group a) = a :=
  funext fun _ => propext point
theorem forth (a : Finset (Fin n)) : group (predicate a) = a :=
  Finset.ext fun _ => point
theorem count_group (a : Sets.Subset n) : (group a).card = Sets.count a :=
  List.toFinset_card_of_nodup ((General.nd_ground n).sublist List.filter_sublist)
theorem count_pred (a : Finset (Fin n)) : Sets.count (predicate a) = a.card := by
  rw [← count_group,forth]

variable {xs : List (Sets.Subset n)}
theorem member {a : Finset (Fin n)} : a ∈ groups xs ↔ predicate a ∈ xs := by
  rw [groups,List.mem_toFinset,List.mem_map]
  exact ⟨by rintro ⟨b,hb,rfl⟩; rwa [back],fun h => ⟨_,h,forth _⟩⟩

theorem cardinal (nd : xs.Nodup) : (groups xs).card = xs.length := by
  have unique : (xs.map group).Nodup := by
    apply nodup_map nd
    intro a _ b _ eq
    exact (back a).symm.trans ((congrArg predicate eq).trans (back b))
  exact (List.toFinset_card_of_nodup unique).trans (List.length_map _)

theorem sizes {r : Nat} (h : ∀ a ∈ xs, Sets.count a = r) :
    ∀ a ∈ groups xs, a.card = r := fun a ha =>
  (count_pred a).symm.trans (h _ (member.mp ha))

theorem shared (h : Sets.NoMatching (fun a => a ∈ xs)) : overlaps (groups xs) := by
  intro g hg
  apply Classical.byContradiction
  intro no
  have dis (i j : Fin 4) (ne : i ≠ j) : Sets.Disjoint (predicate (g i)) (predicate (g j)) :=
    fun p hi hj => no ⟨i,j,ne,p,hi,hj⟩
  exact h _ _ _ _ (member.mp (hg 0)) (member.mp (hg 1)) (member.mp (hg 2)) (member.mp (hg 3))
    (dis 0 1 (by decide)) (dis 0 2 (by decide)) (dis 0 3 (by decide))
    (dis 1 2 (by decide)) (dis 1 3 (by decide)) (dis 2 3 (by decide))

theorem avoids (room : 3 ≤ n) (h : ¬Sets.ThreeCover (fun a => a ∈ xs)) :
    escapes (groups xs) := by
  intro C hc
  let all := (List.finRange n).toFinset
  have inc : C ⊆ all := fun p _ => List.mem_toFinset.mpr (List.mem_finRange p)
  have size : 3 ≤ all.card := by
    rw [show all.card = n from (List.toFinset_card_of_nodup (List.nodup_finRange n)).trans
      List.length_finRange]
    exact room
  obtain ⟨t,ct,_,sz⟩ := Finset.exists_subsuperset_card_eq inc hc size
  apply Classical.byContradiction
  intro no
  apply h
  refine ⟨predicate t,(count_pred t).trans sz,?_⟩
  intro a ha
  apply Classical.byContradiction
  intro miss
  exact no ⟨group a,member.mpr ((back a).symm ▸ ha),fun p hp hc' => miss ⟨p,point.mp hp,ct hc'⟩⟩

theorem six (lo : SixAt25) : Lower.Six := by
  intro xs nd unif nf nc
  exact lo.2 ⟨groups xs,sizes unif,shared nf,avoids (by decide) nc,cardinal nd⟩

theorem ceiling :
    (if 29 < 28 then Nat.choose 29 7 else max (Nat.choose 27 7)
       (Nat.choose 29 7 - Nat.choose (29-3) 7)) = 902980 := by decide +kernel

theorem seven (lo : SevenAt29) : Lower.Seven := by
  intro xs nd unif nf
  rw [← ceiling]
  exact lo.2 ⟨groups xs,sizes unif,shared nf,cardinal nd⟩

theorem lower (h6 : SixAt25) (h7 : SevenAt29) : Bound6 ∧ Bound7 :=
  ⟨Lower.six (six h6),Lower.seven (seven h7)⟩
end
end EMC.U.Projection.Concrete.FromFinset
#print axioms EMC.U.Projection.Concrete.FromFinset.lower
