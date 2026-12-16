import AllRanks

/-! Extensional formulation over actual subsets of Fin n. A set is its
membership predicate. Uniformity excludes every non-eight-set from the
family, so equality in the conclusion is literal predicate equality. -/
namespace EMC.Sets
open General
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
open Classical

abbrev Subset (n : Nat) := Fin n → Prop
abbrev System (n : Nat) := Subset n → Prop
variable {n : Nat}

def pointsOf (A : Subset n) := (ground n).filter (fun x => decide (A x))
def asSet (a : E n) : Subset n := fun x => x ∈ a
def count (A : Subset n) := (pointsOf A).length
def Uniform (F : System n) := ∀ A, F A → count A = 8
def Disjoint (A B : Subset n) := ∀ x, A x → ¬B x
def NoMatching (F : System n) :=
  ∀ A B C D, F A → F B → F C → F D →
    Disjoint A B → Disjoint A C → Disjoint A D →
    Disjoint B C → Disjoint B D → Disjoint C D → False

def members (F : System n) :=
  ((edges n 8).map asSet).filter fun A => decide (F A)
def cardinal (F : System n) := (members F).length
def tripleStar (T : Subset n) : System n := fun A => count A = 8 ∧ ∃ x, A x ∧ T x
def IsTripleStar (F : System n) := ∃ T : Subset n, count T = 3 ∧ F = tripleStar T
def Attains (n m : Nat) := ∃ F : System n, Uniform F ∧ NoMatching F ∧ cardinal F = m
def Largest (n m : Nat) :=
  (∀ F : System n, Uniform F → NoMatching F → cardinal F ≤ m) ∧ Attains n m

def encode (F : System n) : Fam n := fun a => decide (F (asSet a))
def decode (G : Fam n) : System n := fun A => count A = 8 ∧ G (pointsOf A) = true

theorem mem_points (A : Subset n) (x : Fin n) : x ∈ pointsOf A ↔ A x := by
  simp [pointsOf,mem_ground]
theorem to_set (A : Subset n) : asSet (pointsOf A) = A :=
  funext fun x => propext (mem_points A x)
theorem to_list {a : E n} (ha : a ∈ edges n 8) : pointsOf (asSet a) = a :=
  General.image_eq (nd_ground _) (sub ha) _ (fun _ _ => Iff.of_eq decide_eq_true_eq)
theorem count_edge {a : E n} (ha : a ∈ edges n 8) : count (asSet a) = 8 := by
  rw [count,to_list ha,len ha]
theorem points_edge {A : Subset n} (ha : count A = 8) : pointsOf A ∈ edges n 8 :=
  (mem_picks _ _ _).mpr ⟨List.filter_sublist,ha⟩

theorem members_nodup (F : System n) : (members F).Nodup := by
  apply List.Nodup.sublist List.filter_sublist
  rw [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (nd_edges n 8)
  intro a b ha hb ne eq
  have he := congrArg pointsOf eq
  rw [to_list ha,to_list hb] at he
  exact ne he

theorem members_spec {F : System n} (unif : Uniform F) (A : Subset n) :
    A ∈ members F ↔ F A := by
  rw [members,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun h => h.2,fun h => ⟨List.mem_map.mpr ⟨_,points_edge (unif _ h),to_set _⟩,h⟩⟩

theorem encoded_count (F : System n) : cardinal F = size 8 (encode F) := by
  rw [cardinal,members,List.filter_map,List.length_map]
  rfl

theorem encoded_free {F : System n} (nf : NoMatching F) : Free 8 (encode F) := by
  intro a b c d ma mb mc md
  exact nf (asSet a) (asSet b) (asSet c) (asSet d)
    (of_decide_eq_true ma.2) (of_decide_eq_true mb.2)
    (of_decide_eq_true mc.2) (of_decide_eq_true md.2)

theorem decoded_free {G : Fam n} (nf : Free 8 G) : NoMatching (decode G) := by
  intro A B C D ma mb mc md ab ac ad bc bd cd
  have sep {X Y : Subset n} (h : Disjoint X Y) : Apart (pointsOf X) (pointsOf Y) :=
    fun x hx hy => h x ((mem_points _ _).mp hx) ((mem_points _ _).mp hy)
  exact nf _ _ _ _ ⟨points_edge ma.1,ma.2⟩ ⟨points_edge mb.1,mb.2⟩
    ⟨points_edge mc.1,mc.2⟩ ⟨points_edge md.1,md.2⟩
    (sep ab) (sep ac) (sep ad) (sep bc) (sep bd) (sep cd)

theorem decoded_count (G : Fam n) : cardinal (decode G) = size 8 G := by
  rw [encoded_count]
  have eq : ∀ a ∈ edges n 8, encode (decode G) a = G a := by
    intro a ha
    simp [encode,decode,count_edge ha,to_list ha]
  exact (compare_filters _ _ _ (fun a ha h => (eq a ha).symm.trans h)).2.mpr eq

theorem star_iff {F : System n} (unif : Uniform F) : Full 8 (encode F) ↔ IsTripleStar F := by
  constructor
  · rintro ⟨T,ht,eq⟩
    let S : Subset n := fun x => T x = true
    refine ⟨S,?_,?_⟩
    · simpa [count,pointsOf,S,weight] using ht
    · funext A
      apply propext
      have char (h : count A = 8) : F A ↔ ∃ x, A x ∧ S x := by
        have rel := Bool.eq_iff_iff.mp (eq _ (points_edge h))
        rw [encode,decide_eq_true_eq,to_set,General.hit] at rel
        simp only [mem_points] at rel
        exact rel
      exact ⟨fun h => ⟨unif _ h,(char (unif _ h)).mp h⟩,fun h => (char h.1).mpr h.2⟩
  · rintro ⟨T,ht,rfl⟩
    refine ⟨fun x => decide (T x),ht,?_⟩
    intro a ha
    apply Bool.eq_iff_iff.mpr
    rw [encode,decide_eq_true_eq,General.hit]
    simp only [tripleStar,count_edge ha,true_and,asSet,decide_eq_true_eq]

theorem attainment (n : Nat) : Attains n (value n) := by
  obtain ⟨G,ng,sg⟩ := General.attained n
  exact ⟨decode G,fun _ h => h.1,decoded_free ng,(decoded_count G).trans sg⟩

theorem at_most_32 (n : Nat) (hn : n ≤ 32) : Largest n (value n) := by
  refine ⟨?_,attainment n⟩
  intro F _ nf
  rw [encoded_count]
  exact (small n hn).1 _ (encoded_free nf)

theorem from_exact (n : Nat) (h : Exact n 8) (F : System n) (unif : Uniform F)
    (nf : NoMatching F) :
    cardinal F ≤ B n 8 ∧ (cardinal F = B n 8 ↔ IsTripleStar F) := by
  rw [encoded_count,← star_iff unif]
  exact h _ (encoded_free nf)

theorem at_33 (leaves : Leaves.Six) (F : System 33) (unif : Uniform F) (nf : NoMatching F) :
    cardinal F ≤ 8031231 ∧ (cardinal F = 8031231 ↔ IsTripleStar F) := by
  rw [← target33]
  exact from_exact 33 (exact33_iff.mp (Leaves.ofSix leaves)) F unif nf

end
end EMC.Sets
