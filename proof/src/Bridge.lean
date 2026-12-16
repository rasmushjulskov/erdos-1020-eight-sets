import Complete
import Near

/-! Common interface. The arithmetic bound on shifted 33-point families
with an exterior implies rigidity and a deficit for all families without
a three-point cover. All hypotheses are mathematical propositions. -/
namespace EMC.Leaves
def Gap33 : Prop :=
  ∀ F : Family, Shifted F → NoFour F → Exterior F → card F ≤ 8030757

theorem Gap33.strict (g : Gap33) : Strict33 :=
  fun F sh nf ext => Nat.lt_of_le_of_lt (g F sh nf ext) (by decide)

theorem Gap33.classify (g : Gap33) (n : Nat) : Sets.Classified n :=
  Sets.classified_if_strict g.strict n

end EMC.Leaves

namespace EMC.Sets
open General
variable {n : Nat}
def ThreeCover (F : System n) : Prop :=
  ∃ T : Subset n, count T = 3 ∧ ∀ A, F A → ∃ x, A x ∧ T x

theorem threeCover_iff {F : System n} (hu : Uniform F) : Near.HasCover (encode F) ↔ ThreeCover F := by
  constructor
  · rintro ⟨T,ht,out⟩
    let S : Subset n := fun x => T x = true
    refine ⟨S,?_,?_⟩
    · simpa [S,count,pointsOf,weight] using ht
    · intro A ha
      have m : encode F (pointsOf A) = true := by simp [encode,to_set,ha]
      obtain ⟨x,hx,tx⟩ := (General.hit _ _).mp (out _ ⟨points_edge (hu _ ha),m⟩)
      exact ⟨x,(mem_points _ _).mp hx,tx⟩
  · rintro ⟨S,hs,cov⟩
    classical
    refine ⟨fun x => decide (S x), hs, ?_⟩
    intro a ma
    obtain ⟨x,hx,sx⟩ := cov _ (of_decide_eq_true ma.2)
    exact (General.hit _ _).mpr ⟨x,hx,decide_eq_true sx⟩

theorem transfer_deficit {d k : Nat} (room : 18 + k ≤ n) (pos : 0 < binom (k-7) 7)
    (cost : d ≤ binom k 7)
    (bound : ∀ G : Fam n, General.Shifted 8 G → Free 8 G →
      ∀ e, InFam 8 G e → star centres3 e ≠ true → size 8 G + d ≤ B n 8)
    {F : System n} (hu : Uniform F) (nf : NoMatching F) (nc : ¬ThreeCover F) :
    cardinal F + d ≤ B n 8 := by
  rw [encoded_count]
  exact Near.transfer_deficit room pos cost bound (encoded_free nf)
    (fun h => nc ((threeCover_iff hu).mp h))
end EMC.Sets
#print axioms EMC.Sets.transfer_deficit
