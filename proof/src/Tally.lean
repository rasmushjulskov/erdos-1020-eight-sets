import Pieces
import Four

/-! Accounting for the deadline inequalities, including repeated positions
and a possible fixed edge. The ticket is never trusted by the arithmetic. -/
namespace EMC.U.Dispatch
open Assembly Cuts.Account
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

structure Job where
  a : Nat
  ticket : Nat
  credits : List (Nat × Nat)

def Valid (v : Region) (r : Job) : Prop :=
  ∀ {F : Family}, Shifted F → NoFour F → Facts v F →
    r.a * common ≤ Sampling.total r.credits (fun p => p.2 * rate (holes F) p.1)

def All (v : Region) (rs : List Job) : Prop := ∀ r ∈ rs, Valid v r

theorem join {v x y} (f : All v x) (g : All v y) : All v (x ++ y) := by
  intro r hr
  rcases List.mem_append.mp hr with hx|hy
  · exact f r hx
  · exact g r hy

def one (r : Four.Record) : Job := ⟨r.a,0,[(r.k,r.c)]⟩
theorem singles {v : Region} {rs : List Four.Record} (h : rs.all Four.check = true) :
    All v (rs.map one) := by
  intro r hr F sh nf _
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  simpa only [one,Sampling.total,Nat.add_zero] using Four.sound (List.all_eq_true.mp h x hx) sh nf

def readCredit (x : Nat) : Nat × Nat := (x % 8589934592, x / 8589934592)
def job (a ticket : Nat) (xs : List Nat) : Job := ⟨a,ticket,xs.map readCredit⟩
def items (r : Job) : List Terms := r.credits.map (fun p => [(p.1,(p.2 : Int))])
def rhs (rs : List Job) := Z rs (fun r => (r.a : Int))
def lhs (rs : List Job) := combine 16 (rs.flatMap items)
def lhsAt (m : Vector) (r : Job) : Int :=
  (Sampling.total r.credits (fun p => p.2 * rate m p.1) : Int)

theorem eval (m : Vector) (rs : List Job) :
    total m (lhs rs) = Z rs (lhsAt m) := by
  rw [lhs, combine_total,zflat]
  have help (r : Job) : Z (items r) (total m) = lhsAt m r := by
    unfold items lhsAt
    induction r.credits with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons,Z,cons,nil,Int.add_zero,Sampling.total,Int.natCast_add,
        Int.natCast_mul] at ih ⊢
      rw [ih]
  simp only [help]

structure Sum (rs : List Job) (z : Int) (xs : Terms) : Prop where
  const : rhs rs = z
  linear : ∀ m, total m (lhs rs) = total m xs

theorem pack {rs z xs} (h : (rhs rs == z && lhs rs == xs) = true) :
    Sum rs z xs :=
  ⟨eq_of_beq (Bool.and_eq_true _ _ |>.mp h).1,
   fun _ => congrArg _ (eq_of_beq (Bool.and_eq_true _ _ |>.mp h).2)⟩

theorem glue {rs ss a b x y z c} (u : Sum rs a x) (w : Sum ss b y)
    (h : (a+b == c && plus x y == z) = true) : Sum (rs++ss) c z := by
  obtain ⟨add,eq⟩ := (Bool.and_eq_true _ _).mp h
  constructor
  · rw [rhs,zAppend,← eq_of_beq add,← u.const,← w.const]; rfl
  · intro m
    rw [← eq_of_beq eq,plus_total,← u.linear m,← w.linear m,eval,eval,eval,zAppend]

def column (s : Nat → Nat) : List Nat → Terms
  | [] => []
  | c::cs => emit (key c) (stream (s c)) (column s cs)
def columns (s : Nat → Nat) (cs : List (List Nat)) := cs.flatMap (column s)
def Lines (s : Nat → Nat) (cs : List (List Nat)) (xs : Terms) :=
  ∀ m, total m (columns s cs) = total m xs
theorem lines {s cs xs} (h : (columns s cs == xs) = true) : Lines s cs xs :=
  fun _ => congrArg _ (eq_of_beq h)
theorem more {s c d x y} (hx : Lines s c x) (hy : Lines s d y) :
    Lines s (c++d) (x++y) := by
  intro m
  rw [append,← hx m,← hy m]
  simp only [columns,List.flatMap_append,append]

theorem colEq (s : Nat → Nat) (m : Vector) (cs : List Nat)
    (ok : ∀ c ∈ cs, profileOK c = true) :
    total m (column s cs) = Z cs (fun c => stream (s c) * y m c) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [column,emit_total,ih (fun d hd => ok d (by simp [hd])),Z,y_rate _ (ok c (by simp))]

theorem colsEq (s : Nat → Nat) (m : Vector) (cs : List (List Nat))
    (ok : ∀ c ∈ cs.flatten, profileOK c = true) :
    total m (columns s cs) = Z cs.flatten (fun c => stream (s c) * y m c) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [columns,List.flatMap_cons,append,List.flatten_cons,zAppend]
    rw [colEq s m c (fun d hd => ok d (by simp [hd]))]
    exact congrArg (_ + ·) (ih (fun d hd => ok d (by simp [hd])))

def Agrees (r : Cert) (s : Nat → Nat) (b : List Nat) (rs : List Job) : Prop :=
  ∀ m, margin r s b m = Z rs (lhsAt m) - H * rhs rs

theorem agree {r : Cert} {v s b rs z x y} (ok : Bounds v r) (u : Sum rs z x)
    (l : Lines s r.columns y) (h : (Z b stream == z && x == y) = true) :
    Agrees r s b rs := by
  have hc : Correct r := by
    intro c a
    exact (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp (ok c a)).1)).1
  obtain ⟨f,g⟩ := (Bool.and_eq_true _ _).mp h
  intro m
  rw [margin,← colsEq s m _ hc,l m,← eq_of_beq g,← u.linear m,eval,u.const,eq_of_beq f]

def Proven (v : Region) (r : Cert) (s : Nat → Nat) (b : List Nat) :=
  ∀ {F : Family}, Shifted F → NoFour F → Facts v F → Row r (holes F) s b

theorem finish {v r s b rs} (h : Agrees r s b rs) (ok : All v rs) : Proven v r s b := by
  intro F sh nf facts
  apply Int.sub_nonneg.mp
  change 0 ≤ margin r s b (holes F)
  rw [h,Int.sub_nonneg,rhs,← zMul]
  apply zMono
  intro p hp
  have le := Int.ofNat_le.mpr (ok p hp sh nf facts)
  rw [Int.natCast_mul,Int.mul_comm] at le
  exact le

end EMC.U.Dispatch
#print axioms EMC.U.Dispatch.agree
#print axioms EMC.U.Dispatch.finish

namespace EMC.U.Dispatch
open Cuts.Account
def unfoldPack : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x == 0 then [] else (x % 41538374868278621028243970633760768) ::
                  unfoldPack n (x / 41538374868278621028243970633760768)
def unroll (xs : List Nat) := readEntries (xs.flatMap (unfoldPack 48))
end EMC.U.Dispatch
