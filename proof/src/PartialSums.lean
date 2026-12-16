import MultiCheck
namespace EMC.U.Projection.Concrete.Blocks
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
def layers (i k : Nat) := picks (marked (sixAt i)) k
def portion (i k : Nat) (xs : List (Small 25)) :=
  addAll xs (part (sixAt i) (6-k))
def sectionSum (i k : Nat) := portion i k (layers i k)
theorem portions {i k a b : Nat} {xs ys : List (Small 25)}
    (p : portion i k xs = some a) (q : portion i k ys = some b) :
    portion i k (xs++ys) = some (a+b) := by
  induction xs generalizing a with
  | nil =>
    have e : 0 = a := Option.some.inj p
    rw [List.nil_append,← e,Nat.zero_add,q]
  | cons x xs ih =>
    unfold portion at p ⊢
    rw [addAll] at p
    simp only [combine,Option.bind_eq_some_iff,Option.some.injEq] at p
    obtain ⟨l,hl,t,ht,e⟩ := p
    have r := ih ht
    unfold portion at r
    rw [List.cons_append,addAll,hl,r,← e,Nat.add_assoc]
    rfl
theorem levels {i a b c d e f g : Nat} (hi : i < 769)
    (w : ways (marked (sixAt i)) 6 = [0,1,2,3,4,5,6])
    (p0 : sectionSum i 0 = some a) (p1 : sectionSum i 1 = some b)
    (p2 : sectionSum i 2 = some c) (p3 : sectionSum i 3 = some d)
    (p4 : sectionSum i 4 = some e) (p5 : sectionSum i 5 = some f)
    (p6 : sectionSum i 6 = some g)
    (eq : a+(b+(c+(d+(e+(f+g))))) = histogram i) : multi i = true := by
  rw [multi,ite_eq_left hi,byMarks,w]
  apply beq_iff_eq.mpr
  change addAll [0,1,2,3,4,5,6] (sectionSum i) = _
  simp only [addAll,p0,p1,p2,p3,p4,p5,p6,combine,Option.bind_some,Nat.add_zero,eq]
end EMC.U.Projection.Concrete.Blocks
