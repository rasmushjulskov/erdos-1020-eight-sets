import Profiles
namespace EMC.U.Order
open Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {α β : Type}

/-- Normalized expectation comparison by counting a finite biregular
relation. The intervals can have different cardinalities. -/
def reg (xs : List α) (ys : List β) (rel : α → β → Bool) (a b : Nat) :=
  decide (0 < a) && (xs.length * a == ys.length * b) &&
    xs.all (fun x => a == (ys.filter (rel x)).length) &&
    ys.all (fun y => b == (xs.filter fun x => rel x y).length)

theorem relation {xs : List α} {ys : List β} {rel : α → β → Bool} {a b : Nat}
    (ok : reg xs ys rel a b = true) (f : α → Nat) (g : β → Nat)
    (step : ∀ x ∈ xs, ∀ y ∈ ys, rel x y = true → f x ≤ g y) :
    ys.length * total xs f ≤ xs.length * total ys g := by
  simp only [reg,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨pos,size⟩,rows⟩,cols⟩ := ok
  have one : a * total xs f ≤ b * total ys g := by
    calc
      _ = total xs (fun x => total ys (fun y => if rel x y then f x else 0)) := by
        rw [← Sampling.mul]
        apply Sampling.congr
        intro x hx
        rw [← restricted ys (rel x) (fun _ => f x),const,rows x hx]
      _ ≤ total xs (fun x => total ys (fun y => if rel x y then g y else 0)) := by
        apply mono
        intro x hx
        apply mono
        intro y hy
        cases e : rel x y
        · exact Nat.le_refl _
        · exact step x hx y hy e
      _ = _ := by
        rw [interchange xs ys (fun x y => if rel x y then g y else 0),← Sampling.mul]
        apply Sampling.congr
        intro y hy
        rw [← restricted xs (fun x => rel x y) (fun _ => g y),const,cols y hy]
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_left_comm a ys.length,Nat.mul_left_comm a xs.length,
    ← Nat.mul_assoc xs.length,size,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ one

def early : Edge → Edge → Bool
  | [], [] => true
  | x::xs, y::ys => (x.val ≤ y.val) && early xs ys
  | _, _ => false

theorem early_spec {x y : Edge} (h : early x y = true) : Earlier x y := by
  induction x generalizing y with
  | nil => cases y <;> simp [early,Earlier] at h ⊢
  | cons x xs ih =>
    cases y with
    | nil => simp [early] at h
    | cons y ys =>
      simp only [early,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨h.1,ih h.2⟩

theorem earlier_append {x y u v : Edge} (a : Earlier x y) (b : Earlier u v) :
    Earlier (x ++ u) (y ++ v) := by
  induction x generalizing y with
  | nil => cases y with
    | nil => exact b
    | cons => exact False.elim a
  | cons x xs ih =>
    cases y with
    | nil => exact False.elim a
    | cons y ys => exact ⟨a.1,ih a.2⟩

def Dom (xs ys : List Edge) :=
  ∀ (f g : Edge → Nat),
    (∀ x ∈ xs, ∀ y ∈ ys, Earlier x y → f x ≤ g y) →
    ys.length * total xs f ≤ xs.length * total ys g

def join (xs ys : List Edge) := xs.flatMap (fun x => ys.map (x ++ ·))

theorem join_length (xs ys : List Edge) :
    (join xs ys).length = xs.length * ys.length := by
  simp only [join,Draw.length_flat,List.length_map,const]

theorem total_join (xs ys : List Edge) (f : Edge → Nat) :
    total (join xs ys) f = total xs (fun x => total ys (fun y => f (x++y))) := by
  simp only [join,Draw.total_flat,Witness.total_map]

theorem in_join {xs ys : List Edge} {x y : Edge} (hx : x ∈ xs) (hy : y ∈ ys) :
    x ++ y ∈ join xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem Dom.right {xs ys : List Edge} (h : Dom xs ys) (zs : List Edge) :
    Dom (join xs zs) (join ys zs) := by
  intro f g pair
  rw [join_length,join_length,total_join,total_join,Nat.mul_comm ys.length,Nat.mul_comm xs.length,
      Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  apply h
  intro x hx y hy le
  apply mono
  intro z hz
  exact pair _ (in_join hx hz) _ (in_join hy hz) (earlier_append le (Trace.earlier_refl _))

theorem Dom.left {xs ys : List Edge} (h : Dom xs ys) (zs : List Edge) :
    Dom (join zs xs) (join zs ys) := by
  intro f g pair
  rw [join_length,join_length,total_join,total_join,Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [← Sampling.mul,← Sampling.mul]
  apply mono
  intro z hz
  apply h
  intro x hx y hy le
  exact pair _ (in_join hz hx) _ (in_join hz hy) (earlier_append (Trace.earlier_refl _) le)

theorem join_assoc (xs ys zs : List Edge) :
    join (join xs ys) zs = join xs (join ys zs) := by
  simp [join,List.flatMap_map,List.flatMap_assoc,List.map_flatMap,Function.comp_def]

theorem realize_append (p q : Plan) :
    realize (p ++ q) = join (realize p) (realize q) := by
  induction p with
  | nil => simp [realize,join]
  | cons s p ih =>
    rcases s with ⟨b,k⟩
    change join (picks b k) (realize (p++q)) = join (join (picks b k) (realize p)) (realize q)
    rw [ih,join_assoc]

abbrev Local := Edge × Edge
def pairs (b d : Edge) (i j : Nat) : List Local :=
  (picks b i).flatMap fun x => (picks d j).map fun y => (x,y)
def cat (p : Local) := p.1 ++ p.2
def link (x y : Local) :=
  under y.1 x.1 && under x.2 y.2 && early (cat x) (cat y)
def stepOK (b d : Edge) (i j : Nat) :=
  reg (pairs b d (i+1) j) (pairs b d i (j+1)) link
    ((i+1)*(d.length-j)) ((b.length-i)*(j+1))
theorem pair_cat (b d : Edge) (i j : Nat) :
    (pairs b d i j).map cat = join (picks b i) (picks d j) := by
  simp [pairs,cat,join,List.map_flatMap,Function.comp_def]

theorem dominate {b d : Edge} {i j : Nat} (ok : stepOK b d i j = true) :
    Dom (join (picks b (i+1)) (picks d j)) (join (picks b i) (picks d (j+1))) := by
  rw [← pair_cat,← pair_cat]
  intro f g h
  rw [List.length_map,List.length_map,Witness.total_map,Witness.total_map]
  apply relation ok
  intro x hx y hy e
  exact h _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
    (early_spec ((Bool.and_eq_true _ _).mp e).2)

theorem adjacent {b d : Edge} {i j : Nat} (ok : stepOK b d i j = true) (p q : Plan) :
    Dom (realize (p ++ (b,i+1)::(d,j)::q)) (realize (p ++ (b,i)::(d,j+1)::q)) := by
  rw [realize_append,realize_append]
  apply Dom.left
  have h := (dominate ok).right (realize q)
  rw [join_assoc,join_assoc] at h
  exact h

theorem monotone {F : Family} (sh : Shifted F) {k l : Nat}
    (hk : ∀ e ∈ bucket k, e ∈ allEdges) (hl : ∀ e ∈ bucket l, e ∈ allEdges)
    (h : Dom (bucket k) (bucket l)) :
    (bucket l).length * holes F k ≤ (bucket k).length * holes F l := by
  unfold holes
  rw [← Sampling.count,← Sampling.count]
  apply h
  intro x hx y hy ord
  cases a : F x <;> cases b : F y <;> simp
  have := sh x y (hk x hx) ⟨hl y hy,b⟩ ord
  simp [a] at this

end EMC.U.Order
#print axioms EMC.U.Order.adjacent
#print axioms EMC.U.Order.monotone
#check EMC.U.Order.monotone
