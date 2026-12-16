import Transfer

/-! Translate the two remaining rank inequalities to statements about
arbitrary lists of distinct subsets. Only the six-set bound requires
absence of a three-point cover. No shiftedness is needed as an input to
those two external statements. -/
namespace EMC.U.Projection.Concrete.Lower
open General General.Critical Sets Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n r : Nat} {G : Fam n}

def Six : Prop :=
  ∀ xs : List (Sets.Subset 25), xs.Nodup → (∀ A ∈ xs, Sets.count A = 6) →
    NoMatching (fun A => A ∈ xs) → ¬ ThreeCover (fun A => A ∈ xs) → xs.length ≤ 100947
def Seven : Prop :=
  ∀ xs : List (Sets.Subset 29), xs.Nodup → (∀ A ∈ xs, Sets.count A = 7) →
    NoMatching (fun A => A ∈ xs) → xs.length ≤ 902980

def family (r : Nat) (G : Fam n) := ((edges n r).filter G).map asSet
theorem length (r : Nat) (G : Fam n) : (family r G).length = General.size r G := List.length_map _
theorem listed {A : Sets.Subset n} :
    A ∈ family r G ↔ ∃ x, InFam r G x ∧ asSet x = A := by
  simp only [family, List.mem_map, List.mem_filter, InFam]

theorem recover_edge {a : E n} (h : a ∈ edges n r) : pointsOf (asSet a) = a :=
  General.image_eq (nd_ground _) (sub h) _ (fun _ _ => Iff.of_eq decide_eq_true_eq)

theorem unique (r : Nat) (G : Fam n) : (family r G).Nodup := by
  apply nodup_map ((nd_edges n r).sublist List.filter_sublist)
  intro x hx y hy e
  have a := congrArg pointsOf e
  rwa [recover_edge (List.mem_filter.mp hx).1,recover_edge (List.mem_filter.mp hy).1] at a

theorem uniform (r : Nat) (G : Fam n) : ∀ A ∈ family r G, Sets.count A = r := by
  intro A h
  obtain ⟨x,hx,rfl⟩ := listed.mp h
  rw [Sets.count,recover_edge hx.1,len hx.1]

theorem free (h : Free r G) : NoMatching (fun A => A ∈ family r G) := by
  intro A B C D a b c d
  obtain ⟨x,hx,rfl⟩ := listed.mp a
  obtain ⟨y,hy,rfl⟩ := listed.mp b
  obtain ⟨z,hz,rfl⟩ := listed.mp c
  obtain ⟨w,hw,rfl⟩ := listed.mp d
  exact h _ _ _ _ hx hy hz hw

theorem escapes {G : Fam 25} (h : Clique G) :
    ¬ ThreeCover (fun A => A ∈ family 6 G) := by
  classical
  rintro ⟨T,ht,cov⟩
  let p := fun i : Fin 25 => decide (T i)
  have first : nineLabels.Sublist (General.ground 25) := List.filter_sublist
  have small : (nineLabels.filter p).length ≤ 3 :=
    Nat.le_trans (first.filter p).length_le (Nat.le_of_eq ht)
  let rest := nineLabels.filter (fun i => !(p i))
  have large : 6 ≤ rest.length := by
    have split := complementary nineLabels p
    have sz : nineLabels.length = 9 := by decide +kernel
    unfold rest
    omega
  let a := rest.take 6
  have sub : a.Sublist nineLabels := (List.take_sublist _ _).trans List.filter_sublist
  have edge : a ∈ General.edges 25 6 := (mem_picks _ _ _).mpr
    ⟨sub.trans first,(List.length_take.trans (Nat.min_eq_left large))⟩
  have fa : G a = true := h a edge (fun i hi =>
    of_decide_eq_true (List.mem_filter.mp (sub.subset hi)).2)
  obtain ⟨i,hi,ti⟩ := cov (asSet a) (listed.mpr ⟨a,⟨edge,fa⟩,rfl⟩)
  have absent := (List.mem_filter.mp ((List.take_sublist 6 rest).subset hi)).2
  simp [p,ti] at absent

theorem six (assumeSix : Six) : Bound6 := by
  intro G sh nf e
  rw [← length]
  exact assumeSix _ (unique _ G) (uniform _ G) (free nf) (escapes (clique_of_E6 sh e))

theorem seven (assumeSeven : Seven) : Bound7 := by
  intro G _ nf _
  rw [← length]
  exact assumeSeven _ (unique _ G) (uniform _ G) (free nf)
end EMC.U.Projection.Concrete.Lower
#print axioms EMC.U.Projection.Concrete.Lower.six
#print axioms EMC.U.Projection.Concrete.Lower.seven
