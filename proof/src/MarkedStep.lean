import WideStrip
import ManyMarks

/-! The two-mark packing in a link. The deletion supplies all fifteen
witnesses by omitting pairs from its last six distinguished points. -/
namespace Erdos1020.Exterior
open Finset Four Four.Next Erdos1020Proof
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {n k d e b : ℕ} {H : Family (n+1)}

theorem marked_link (G : Game H (k+3)) (pos : 1 ≤ k) (cap : 4*(k+3) ≤ n)
    (wide : sparseLimit n k < (outs (part H false)).card) :
    (part H true).card + markLoss (n-(k+8)) k 6 ≤
      star n (k+2) + (outs (part H true)).card := by
  obtain ⟨J,sub,sz,bl⟩ := six_witnesses (drop_game G cap) pos (by omega) wide
  obtain ⟨grid⟩ := chart_exists (t:=n-(k+8)) (strip_away (k+8) (n:=n))
    (by rw [strip_count (by omega) (by omega)]; omega)
  apply from_holes (last_game G cap) (by omega)
  rw [← sz]
  exact marked_holes grid (by omega) sub (by omega) (fun x hx y hy ne =>
    G.blocks_link (by omega) (bl x hx y hy ne))

theorem improve (pos : 1 ≤ k) (cap : 4*(k+3) ≤ n) (base : ManyGap n (k+3) d)
    (prev : ManyGap n (k+2) b) (sparse : sparseLimit n k + 1 ≤ e)
    (large : twoLoss (n-(k+7)) k + d + b ≤ penalty n (k+2) + e)
    (few : twoLoss (n-(k+7)) k + d + 1 ≤ markLoss (n-(k+8)) k 6 + e) :
    ManyGap (n+1) (k+3) e :=
  advance_by cap base prev sparse (fun G w => marked_link G pos cap w) large few

end Erdos1020.Exterior
#print axioms Erdos1020.Exterior.marked_link
#print axioms Erdos1020.Exterior.improve
