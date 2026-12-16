import TallyMaps
import LowerInterface

/-! The reference data have the correct mass modulo the digit base
minus one. This necessary check cannot certify the individual bins. -/
namespace EMC.U.Projection.Concrete
open Sampling General.Critical
set_option maxHeartbeats 120000000
set_option maxRecDepth 150000
set_option Elab.async false

def massAt (i : Nat) := if i < 769 then 177100 else 1560780
theorem sizes : (ground 25 6).length = 177100 ∧ (ground 29 7).length = 1560780 := by
  simp only [ground,picks_length,List.length_finRange]
  decide +kernel

theorem total_inputs :
    sixPages.flatten.length * (ground 25 6).length +
    sevenPages.flatten.length * (ground 29 7).length = 515459440 := by
  rw [sixCount,sevenCount,sizes.1,sizes.2]

theorem total_mass {n r : Nat} {f : Frame n} (h : Valid r f) :
    total (representatives r f) Prod.snd = (ground n r).length := by
  have sm := grouped_sum h (fun _ => 1)
  simp only [Nat.mul_one,Sampling.const] at sm
  exact sm.symm

def congruent (i : Nat) :=
  histogram i % 18446744073709551615 == massAt i

theorem all_residues : (List.range 1012).all congruent = true := by decide +kernel
theorem residue {i : Nat} (hi : i < 1012) :
    histogram i % 18446744073709551615 = massAt i :=
  eq_of_beq (List.all_eq_true.mp all_residues i (List.mem_range.mpr hi))

theorem all_if_evaluated (six : Bound6) (seven : Bound7) (h : allMaps = true) :
    ∀ n, Sets.Classified n := (from_evaluation h).all_sizes six seven

end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.all_residues
#print axioms EMC.U.Projection.Concrete.all_if_evaluated
