import BlockShuffle
import Centros

/-! A projection removing four positions. Three earlier positions are
reserved for sets containing their respective marks. The last position
can be used repeatedly, since by then all four places are available. -/
namespace Erdos1020.Block
open Four Finset
variable {n k r m b : ℕ} {F : Family n} {C : Blocks n k}
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

structure Sites (n : ℕ) where
  a : Fin n
  b : Fin n
  c : Fin n
  z : Fin n
  x : Fin n
  y : Fin n
  w : Fin n

namespace Sites
variable (s : Sites n)

def reserved : Edge n := {s.a,s.b,s.c,s.z}
def marks : Edge n := {s.x,s.y,s.w}
def pool : Edge n := univ \ s.reserved
def choice (A : Edge n) : Fin n :=
  if s.x ∈ A then s.a else if s.y ∈ A then s.b else if s.w ∈ A then s.c else s.z

def lift (A : Edge n) : Edge n := insert (s.choice A) A

structure Good (C : Blocks n k) : Prop where
  four : s.reserved.card = 4
  xy : s.x ≠ s.y
  xw : s.x ≠ s.w
  yw : s.y ≠ s.w
  clear : s.marks ⊆ s.pool
  first : C s.a < C s.z
  second : C s.b < C s.z
  third : C s.c < C s.z

theorem chosen (A : Edge n) : s.choice A ∈ s.reserved := by
  unfold choice
  split_ifs <;> simp [reserved]

theorem outside {A : Edge n} (sub : A ⊆ s.pool) : Disjoint A s.reserved :=
  (subset_sdiff.mp sub).2

theorem distinct (g : s.Good C) {A B : Edge n} (ab : Disjoint A B)
    (e : s.choice A = s.choice B) : s.choice A = s.z := by
  have ha : s.a ∉ ({s.b,s.c,s.z} : Edge n) := by
    intro h
    have q := g.four
    rw [reserved,insert_eq_of_mem h] at q
    have p := card_insert_le s.b ({s.c,s.z} : Edge n)
    have t := card_insert_le s.c ({s.z} : Edge n)
    rw [card_singleton] at t
    omega
  have hb : s.b ∉ ({s.c,s.z} : Edge n) := by
    intro h
    have q := g.four
    rw [reserved,insert_eq_of_mem h] at q
    have p := card_insert_le s.a ({s.c,s.z} : Edge n)
    have t := card_insert_le s.c ({s.z} : Edge n)
    rw [card_singleton] at t
    omega
  have hc : s.c ≠ s.z := fun h => (g.third.ne (congrArg C h))
  simp only [mem_insert,mem_singleton,not_or] at ha hb
  have no := disjoint_left.mp ab
  unfold choice at e ⊢
  split_ifs at e ⊢ <;> first | rfl | grind

theorem fit (ordered : Monotone C) (g : s.Good C) {σ : Equiv.Perm (Fin n)}
    (keep : σ ∈ group C) (A : Fin 4 → Edge n) (sub : ∀ i, A i ⊆ s.pool)
    (dis : ∀ i j, i ≠ j → Disjoint (A i) (A j)) (t : ℕ) (ht : t ≤ n) :
    ∑ i, occ ((s.lift (A i)).map σ.toEmbedding) t ≤ t := by
  let V := s.reserved.map σ.toEmbedding
  let B i := (A i).map σ.toEmbedding
  let f i := σ (s.choice (A i))
  have mem (i) : f i ∈ V := mem_map.mpr ⟨_,s.chosen _,rfl⟩
  have avoid (i) : Disjoint (B i) V := (disjoint_map _).mpr (s.outside (sub i))
  have base : ∑ i, occ (B i) t ≤ (segment n t \ V).card := by
    have h : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (fun i => cut (B i) t) := by
      intro i _ j _ ne
      exact ((disjoint_map σ.toEmbedding).mpr (dis i j ne)).mono
        (filter_subset _ _) (filter_subset _ _)
    change ∑ i, (cut (B i) t).card ≤ _
    rw [← card_biUnion h]
    apply card_le_card
    intro x hx
    obtain ⟨i,_,m⟩ := mem_biUnion.mp hx
    obtain ⟨a,l⟩ := mem_filter.mp m
    exact mem_sdiff.mpr ⟨segment_mem.mpr l,disjoint_left.mp (avoid i) a⟩
  let I := univ.filter (fun i => (f i).val < t)
  have extras : I.card ≤ (segment n t ∩ V).card := by
    by_cases late : (σ s.z).val < t
    · have h : V ⊆ segment n t := by
        intro x hx
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
        apply segment_mem.mpr
        change (σ u).val < t
        have before (u) (l : C u < C s.z) : (σ u).val < t := by
          have low : C (σ u) < C (σ s.z) := by
            rw [(group_mem C).mp keep,(group_mem C).mp keep]
            exact l
          exact lt_trans (Fin.lt_def.mp (strict_label ordered low)) late
        simp only [reserved,mem_insert,mem_singleton] at hu
        rcases hu with rfl|rfl|rfl|rfl
        · exact before _ g.first
        · exact before _ g.second
        · exact before _ g.third
        · exact late
      rw [inter_eq_right.mpr h,show V.card = 4 from (card_map _).trans g.four]
      exact (card_le_univ I).trans (by simp)
    · apply card_le_card_of_injOn f
      · intro i hi
        exact mem_inter.mpr ⟨segment_mem.mpr (mem_filter.mp hi).2,mem i⟩
      · intro i hi j _ he
        by_contra ne
        have e : s.choice (A i) = s.z := s.distinct g (dis i j ne) (σ.injective he)
        have h : (σ (s.choice (A i))).val < t := (mem_filter.mp hi).2
        exact late (by rwa [e] at h)
  have add (i) : occ ((s.lift (A i)).map σ.toEmbedding) t =
      occ (B i) t + if (f i).val < t then 1 else 0 := by
    rw [lift,map_insert]
    exact occ_add (disjoint_left.mp (avoid i).symm (mem i)) t
  simp_rw [add]
  rw [sum_add_distrib,sum_boole,Nat.cast_id]
  have z := card_sdiff_add_card_inter (segment n t) V
  rw [segment_count ht] at z
  exact (Nat.add_le_add base extras).trans z.le

end Sites
end Erdos1020.Block
#print axioms Erdos1020.Block.Sites.fit
