import Walk
import Slicing
namespace EMC.U.Cuts.Coordinate
open Sampling
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
/-! Express both signed charges on arbitrary vectors, including vectors
outside the physical range. For a backwards move we must subtract each
endpoint from the same reference level. Taking the maximum avoids
truncating either natural subtraction and specializes to the common
denominator on every physical marking. -/

def offset (k d : Nat) (m : Vector) := max common (max (rate m k) (rate m (dest k d)))
def mark (k d : Nat) (m : Vector) (x : Nat) : Nat :=
  if src d < dst d then rate m x else offset k d m - rate m x

def charge (k d : Nat) (m : Vector) (x : Nat) :=
  (shape d).a * common * mark k d m x

theorem difference (k d : Nat) (m : Vector) :
    (charge k d m (dest k d) : Int) - charge k d m k = common * step k d m := by
  have a : rate m k ≤ offset k d m :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have b : rate m (dest k d) ≤ offset k d m :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  unfold charge mark step signed
  by_cases x : src d < dst d
  · simp only [x,ite_true,Int.natCast_mul]
    grind
  · simp only [x,ite_false,Int.natCast_mul,Int.natCast_sub a,Int.natCast_sub b]
    grind

theorem offset_eq {k d} (a : Normal k) (b : Normal (dest k d)) (F : Family) :
    offset k d (holes F) = common :=
  Nat.max_eq_left (Nat.max_le.mpr ⟨rate_le a F,rate_le b F⟩)

structure Entry (k : Nat) where
  d : Nat
  target : Normal (dest k d)
  witness : Var.Cover k (dest k d)
  form : witness.shape = shape d
  direction : witness.right = decide (src d < dst d)

variable {k : Nat}

def comparison (a : Normal k) (F : Family) (e : Entry k) :=
  e.witness.comparison a e.target F

theorem charge_eq (a : Normal k) (F : Family) (e : Entry k) (x : Nat) :
    charge k e.d (holes F) x =
      e.witness.shape.a * common * Var.coveredRate F e.witness.right x := by
  rw [charge,mark,offset_eq a e.target,Var.coveredRate,e.direction,e.form]
  simp only [decide_eq_true_eq]

def lhs (k : Nat) (ds : List Nat) (m : Vector) :=
  total ds (fun d => charge k d m k)
def rhs (k : Nat) (ds : List Nat) (m : Vector) :=
  total ds (fun d => charge k d m (dest k d))

theorem left_eq (a : Normal k) (F : Family) (es : List (Entry k)) :
    total (es.map (comparison a F)) Var.left = lhs k (es.map Entry.d) (holes F) := by
  rw [lhs,Witness.total_map,Witness.total_map]
  apply Sampling.congr
  intro e _
  rw [charge_eq a F e]
  rfl

theorem right_eq (a : Normal k) (F : Family) (es : List (Entry k)) :
    total (es.map (comparison a F)) Var.right = rhs k (es.map Entry.d) (holes F) := by
  rw [rhs,Witness.total_map,Witness.total_map]
  apply Sampling.congr
  intro e _
  rw [charge_eq a F e]
  rfl

theorem combine (k : Nat) (ds : List Nat) (m : Vector) :
    (rhs k ds m : Int) - lhs k ds m = common * Z ds (fun d => step k d m) := by
  induction ds with
  | nil => simp [lhs,rhs,total,Z]
  | cons d ds ih =>
    unfold lhs rhs at *
    rw [total,total,Z,Int.natCast_add,Int.natCast_add,Int.mul_add,← difference,← ih]
    omega

/-- A geometric certificate leaves no signed-coefficient calculation.
Each geometric comparison covers both relevant buckets uniformly. The
energy is the total of the within-slice spreads of the source marking. -/
def energy (F : Family) (e : Entry k) : Nat :=
  let u := e.witness
  u.factor*u.factor*u.us.length*total u.us
    (fun x => Var.spread (Shadows.A u.shape) (Shadows.srcMark F x))

structure Geometry (c : Cut) where
  axes : List (List Edge)
  out : List Edge → Edge
  grid : ((Var.grid axes).map out).Perm (bucket c.k)
  es : List (Entry c.k)
  order : es.map Entry.d = c.ds
  partition : ∀ F, common*common * Var.cost axes (fun u => !(F (out u))) =
      (bucket c.k).length * (bucket c.k).length * total es (energy F)

def Geometry.system {c : Cut} (g : Geometry c) (a : Normal c.k) :
    Var.System c.k (lhs c.k c.ds) (rhs c.k c.ds) where
  G := g.axes
  out := g.out
  matchesGrid := g.grid
  cs F := g.es.map (comparison a F)
  cost_eq F := by
    rw [Witness.total_map]
    exact g.partition F
  left_eq F := by rw [left_eq a F g.es,g.order]
  right_eq F := by rw [right_eq a F g.es,g.order]

theorem single {c : Cut} (z : c.ds = []) (size : volume (plan c.k) = 1) : Nonempty (Geometry c) := by
  have h : (bucket c.k).length = 1 := (realize_length _).trans size
  obtain ⟨e,he⟩ := List.length_eq_one_iff.mp h
  refine ⟨⟨[],fun _ => e,?_,[],z.symm,?_⟩⟩
  · rw [he];exact List.Perm.refl _
  · intro F
    simp [Var.cost,total]

def Nontrivial (cs : List Cut) : Prop :=
  ∀ c ∈ cs, c.ds ≠ [] → Nonempty (Geometry c)

def singleton (c : Cut) := !c.ds.isEmpty || volume (plan c.k) == 1

theorem toSystems {j b cs} (comps : ∀ c ∈ cs, Walk.Comp j b c)
    (singles : cs.all singleton = true) (other : Nontrivial cs) : Walk.Systems j b cs := by
  intro c hc _
  have small : Nonempty (Geometry c) := by
    by_cases z : c.ds = []
    · have h := List.all_eq_true.mp singles c hc
      simp only [singleton,z,List.isEmpty_nil,Bool.not_true,Bool.false_or,beq_iff_eq] at h
      exact single z h
    · exact other c hc z
  obtain ⟨g⟩ := small
  have a : Normal c.k := by
    have comp := comps c hc
    cases b
    · exact comp.1.1
    · exact comp.1.2.1
  exact ⟨_,_,⟨g.system a⟩,combine c.k c.ds⟩

end EMC.U.Cuts.Coordinate
#print axioms EMC.U.Cuts.Coordinate.toSystems
#check EMC.U.Cuts.Coordinate.toSystems
