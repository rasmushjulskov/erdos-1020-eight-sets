import ProjectionBound

namespace Erdos1020.Block
open Finset
variable {k r : ℕ}

def sectionSum (f : Profile (k+1) → ℕ) (r i : ℕ) :=
  ∑ p ∈ plans k (r-i), f (Fin.cons i p)

theorem split_sum (f : Profile (k+1) → ℕ) :
    ∑ p ∈ plans (k+1) r, f p = ∑ i ∈ range (r+1), sectionSum f r i := by
  rw [plans,sum_map,sum_sigma]
  rfl

theorem two_sum (f : Profile (k+2) → ℕ) (i : ℕ) :
    sectionSum f r i = ∑ j ∈ range (r-i+1),
      sectionSum (fun p => f (Fin.cons i p)) (r-i) j :=
  split_sum (fun p => f (Fin.cons i p))
end Erdos1020.Block
#print axioms Erdos1020.Block.two_sum
