import Physical
namespace EMC.U.Var
open Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
/-! Average the local integer inequality over all external choices and
normalize to a common denominator D. No real-valued probability theory
is needed. Here E is in units of D² and U,V are in units of D. -/
theorem normalize (N M J a D e n m E U V : Nat) (pN : 0 < N) (pM : 0 < M) (pJ : 0 < J)
    (bound : 16*M*e + a*N*M*n ≤ a*N*N*m)
    (he : D*D*e = J*N*N*E)
    (hn : D*n = J*N*U)
    (hm : D*m = J*M*V) :
    16*E + a*D*U ≤ a*D*V := by
  have h := Nat.mul_le_mul_left (D*D) bound
  rw [Nat.mul_add,
    show D*D*(16*M*e) = 16*M*(D*D*e) by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm],
    show D*D*(a*N*M*n) = D*(a*N*M)*(D*n) by simp only [Nat.mul_comm,Nat.mul_left_comm],
    show D*D*(a*N*N*m) = D*(a*N*N)*(D*m) by simp only [Nat.mul_comm,Nat.mul_left_comm],
    he,hn,hm] at h
  have pos := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos pJ pN) pN) pM
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add]
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

/-- U and V are the marked fractions, which are missing for a right
move and present for a left move. Physical samples may repeat. -/
structure Comparison (F : Family) (D : Nat) where
  shape : Shadows.Shape
  allowed : shape ∈ Shadows.shapes
  right : Bool
  us : List (Shadows.Slice shape right)
  pos : 0 < us.length
  srcPos : 0 < (Shadows.A shape).length
  dstPos : 0 < (Shadows.B shape).length
  E : Nat
  U : Nat
  V : Nat
  energy : D*D * total us (fun u => spread (Shadows.A shape) (Shadows.srcMark F u)) =
    us.length * (Shadows.A shape).length * (Shadows.A shape).length * E
  src : D * total us (fun u => ((Shadows.A shape).filter (Shadows.srcMark F u)).length) =
    us.length * (Shadows.A shape).length * U
  dst : D * total us (fun u => ((Shadows.B shape).filter (Shadows.dstMark F u)).length) =
    us.length * (Shadows.B shape).length * V

variable {F : Family} {D : Nat}
def left (c : Comparison F D) := c.shape.a * D * c.U
def right (c : Comparison F D) := c.shape.a * D * c.V

theorem comparison (sh : Shifted F) (c : Comparison F D) :
    16*c.E + left c ≤ right c :=
  normalize _ _ _ _ _ _ _ _ _ _ _ c.srcPos c.dstPos c.pos
    (Shadows.average sh c.allowed c.us) c.energy c.src c.dst

theorem grouping (sh : Shifted F) (cs : List (Comparison F D)) :
    16*total cs Comparison.E + total cs left ≤ total cs right := by
  rw [← Sampling.mul,← Sampling.add]
  exact mono cs (fun c _ => comparison sh c)

/-- A partition can use any product presentation with the correct
multiset of physical outputs. The energy equality is an accounting
condition on the chosen coordinate slices. -/
theorem combine {α : Type} (sh : Shifted F) (G : List (List α)) (out : List α → Edge)
    (k Y : Nat) (cs : List (Comparison F D))
    (matchesGrid : ((grid G).map out).Perm (bucket k))
    (pos : 0 < (bucket k).length) (scale : D * holes F k = (bucket k).length * Y)
    (partition : D*D * cost G (fun u => !(F (out u))) =
      (bucket k).length * (bucket k).length * total cs Comparison.E) :
    16*(Y*(D-Y)) + total cs left ≤ total cs right := by
  let w := (bucket k).length
  have a : D * ((bucket k).length - holes F k) = (bucket k).length * (D-Y) := by
    rw [Nat.mul_sub,scale,Nat.mul_comm D,Nat.mul_sub]
  have spreadBound := Nat.mul_le_mul_left (D*D) (spread_preserved G out F k matchesGrid)
  rw [partition,
    show D*D*(holes F k*((bucket k).length - holes F k)) =
        D*holes F k*(D*((bucket k).length - holes F k)) by
      simp only [Nat.mul_assoc,Nat.mul_left_comm],
    scale,a] at spreadBound
  have term : Y*(D-Y) ≤ total cs Comparison.E := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos pos)
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using spreadBound
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 16 term) (Nat.le_refl _)) (grouping sh cs)

theorem low_cut {Y h t S A B : Nat} (y : Y ≤ D) (hy : h ≤ Y) (ht : h*S ≤ t*D)
    (g : 16*(Y*(D-Y)) + A ≤ B) :
    16*(h*S*D) + S*A ≤ S*B + 16*(t*Y*D) := by
  have x := Nat.mul_le_mul_left 16 (low Y D h t S y hy ht)
  rw [Nat.mul_add,Nat.mul_comm (Y*(D-Y)) S,Nat.mul_left_comm 16 S] at x
  have z := Nat.mul_le_mul_left S g
  rw [Nat.mul_add] at z
  omega

theorem high_cut {Y h t S A B : Nat} (hy : Y ≤ h) (hd : h ≤ D) (ht : t*D ≤ h*S) (ts : t ≤ S)
    (g : 16*(Y*(D-Y)) + A ≤ B) :
    16*(t*D*D) + 16*((S-t)*Y*D) + S*A ≤ S*B + 16*(h*S*D) := by
  have x := Nat.mul_le_mul_left 16 (high Y D h t S hy hd ht ts)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm (Y*(D-Y)) S,Nat.mul_left_comm 16 S] at x
  have z := Nat.mul_le_mul_left S g
  rw [Nat.mul_add] at z
  omega
end EMC.U.Var
#print axioms EMC.U.Var.combine
#print axioms EMC.U.Var.low_cut
#print axioms EMC.U.Var.high_cut
#check EMC.U.Var.combine
