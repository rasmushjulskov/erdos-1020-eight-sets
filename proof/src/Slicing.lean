import Rates
namespace EMC.U.Var
open Sampling Shadows
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
/-! Multiplicity certificates for the marginal identities of an entire
coordinate. Each endpoint can cover the corresponding physical profile
a different number of times. No marking or family is used in Perm. -/
variable {α β : Type}

def repeated (n : Nat) (k : Nat) := (List.range n).flatMap (fun _ => bucket k)

def coveredRate (F : Family) (right : Bool) (k : Nat) :=
  if right then rate (holes F) k else common - rate (holes F) k

theorem marked_rate (F : Family) (r : Bool) {k : Nat} (ok : Normal k) :
    common * ((bucket k).filter (marked r F)).length = (bucket k).length * coveredRate F r k := by
  cases r
  · have eq : ((bucket k).filter F).length = (bucket k).length - holes F k := by
      have h := complementary (bucket k) F
      unfold holes
      omega
    change common * ((bucket k).filter F).length = (bucket k).length * (common-rate (holes F) k)
    rw [eq,Nat.mul_sub,exact_rate ok,Nat.mul_sub,Nat.mul_comm common]
  · exact exact_rate ok (holes F)

theorem census (xs : List α) (ys : List β) (out : α → β → Edge)
    {k n} (ok : Normal k)
    (perm : (xs.flatMap fun x => ys.map (out x)).Perm (repeated n k)) (F : Family) (r : Bool) :
    common * total xs (fun x => (ys.filter (fun y => marked r F (out x y))).length) =
      xs.length * ys.length * coveredRate F r k := by
  have size := perm.length_eq
  simp only [repeated,Draw.length_flat,List.length_map,const,List.length_range] at size
  have hits := (perm.filter (marked r F)).length_eq
  simp only [List.filter_flatMap,Draw.length_flat,List.filter_map,List.length_map,repeated,
    const,List.length_range,Function.comp_def] at hits
  rw [hits,size,Nat.mul_left_comm,marked_rate F r ok,Nat.mul_assoc]

theorem energy_unit (J N E w : Nat) (h : common = w * (J*N)) :
    common*common*E = J*N*N*(w*w*J*E) := by
  rw [h]
  simp only [Nat.mul_comm,Nat.mul_left_comm]

structure Cover (k l : Nat) where
  shape : Shape
  allowed : shape ∈ shapes
  right : Bool
  us : List (Slice shape right)
  pos : 0 < us.length
  srcPos : 0 < (A shape).length
  dstPos : 0 < (B shape).length
  i : Nat
  j : Nat
  source : (us.flatMap fun u => (A shape).map u.src).Perm (repeated i k)
  target : (us.flatMap fun u => (B shape).map u.dst).Perm (repeated j l)
  factor : Nat
  exactFactor : common = factor * (us.length * (A shape).length)

def Cover.comparison {k l} (u : Cover k l) (ok : Normal k) (ok' : Normal l) (F : Family) :
    Comparison F common where
  shape := u.shape
  allowed := u.allowed
  right := u.right
  us := u.us
  pos := u.pos
  srcPos := u.srcPos
  dstPos := u.dstPos
  E := u.factor*u.factor*u.us.length*total u.us (fun x => spread (A u.shape) (srcMark F x))
  U := coveredRate F u.right k
  V := coveredRate F u.right l
  energy := energy_unit _ _ _ _ u.exactFactor
  src := census u.us (A u.shape) (fun x => x.src) ok u.source F u.right
  dst := census u.us (B u.shape) (fun x => x.dst) ok' u.target F u.right

theorem Cover.estimate {k l} (u : Cover k l) (ok : Normal k) (ok' : Normal l) {F : Family}
    (sh : Shifted F) :
    16*(u.factor*u.factor*u.us.length*total u.us (fun x => spread (A u.shape) (srcMark F x))) +
      u.shape.a*common*coveredRate F u.right k ≤ u.shape.a*common*coveredRate F u.right l :=
  Var.comparison sh (u.comparison ok ok' F)

end EMC.U.Var
#print axioms EMC.U.Var.census
#print axioms EMC.U.Var.Cover.estimate
#check EMC.U.Var.Cover.estimate
