import Tape
import RouteMoves

namespace EMC.U.Assembly.Transit
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
abbrev ShapeOK (cs : List Nat) := ∀ c ∈ cs, profileOK c = true ∧ valid c = true
abbrev Ready (xs : List Nat) := ∀ x ∈ xs, Normal (site x) ∧ ∀ d ∈ axes, usable x d = true

theorem ready {cs xs} (ok : agrees cs xs = true) (check : ShapeOK cs) : Ready xs := by
  induction cs generalizing xs with
  | nil => cases xs <;> simp_all [agrees,Ready]
  | cons c cs ih =>
    cases xs with
    | nil => simp [agrees] at ok
    | cons x xs =>
      simp only [agrees,good,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
      rw [ShapeOK,List.forall_mem_cons] at check
      rw [Ready,List.forall_mem_cons]
      exact ⟨⟨ok.1.1.1 ▸ normal_col check.1.1 check.1.2,ok.1.2⟩,ih ok.2 check.2⟩

theorem layout {v r t j u} (a : Bounds v r) (b : Checked r t j u) : ShapeOK r.columns.flatten := by
  obtain ⟨_,h⟩ := b.parts
  intro c hc
  have hh := a c hc
  simp only [colOK,Bool.and_eq_true] at hh
  exact ⟨hh.1.1,(h.spec.1.2.1 c hc).2.2⟩

def takeKey (n : Nat) := n % 8589934592
def takeAmount (n : Nat) := n / 8589934592
def move (d n : Nat) : Transfer := ⟨takeKey n,takeKey n - delta d,takeAmount n⟩
def endAt (b : Bool) (d n : Nat) := if b then takeKey n else takeKey n - delta d
def costAt (b : Bool) (m : Vector) (d n : Nat) : Int :=
  (takeAmount n : Int) * rate m (endAt b d n)

theorem read_key {d} (hd : d ∈ axes) (b : Bool) (x : Nat) :
    takeKey (ticket b x d) = endKey b x d := by
  rw [takeKey,ticket,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (end_small hd b x)]

theorem read_amount {d} (hd : d ∈ axes) (b : Bool) (x : Nat) :
    takeAmount (ticket b x d) = amountAt b x d := by
  rw [takeAmount,ticket,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (end_small hd b x),Nat.zero_add]

theorem read_cost {d} (hd : d ∈ axes) (b : Bool) (x : Nat) (m : Vector) :
    costAt b m d (ticket b x d) = (amountAt b x d : Int) * rate m (site x) := by
  rw [costAt,read_amount hd,endAt,read_key hd]
  cases b <;> simp [endKey]

theorem steps {xs d n} (hd : d ∈ axes) (ok : Ready xs)
    (bal : events true d xs = events false d xs)
    (e : n ∈ events true d xs) : To (move d n).k (move d n).l := by
  have e' : n ∈ events false d xs := bal ▸ e
  obtain ⟨x,hx,a,eq⟩ := member e
  obtain ⟨y,hy,_,eq'⟩ := member e'
  have keyX : takeKey n = site x := by rw [eq,read_key hd];rfl
  have keyY : takeKey n - delta d = site y := by rw [eq',read_key hd];simp [endKey]
  have step := (ok _ hx).2 d hd
  simp only [usable,Bool.or_eq_true,beq_iff_eq] at step
  change To (takeKey n) (takeKey n - delta d)
  exact ⟨keyX.symm ▸ (ok _ hx).1,keyY.symm ▸ (ok _ hy).1,
    by change Order.Dom (bucket (takeKey n)) (bucket (takeKey n - delta d))
       rw [keyX]
       exact adjacent hd (step.resolve_left a)⟩

theorem cost_cons {d} (hd : d ∈ axes) (b : Bool) (x : Nat) (xs : List Nat) (m : Vector) :
    Z (events b d (x::xs)) (costAt b m d) =
      (amountAt b x d : Int) * rate m (site x) + Z (events b d xs) (costAt b m d) := by
  rw [events]
  split
  · rename_i h
    simp [beq_iff_eq.mp h]
  · rw [Z,read_cost hd]

theorem zcongr {α : Type} (xs : List α) {f g : α → Int}
    (eq : ∀ x ∈ xs, f x = g x) : Z xs f = Z xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at eq
    rw [Z,Z,eq.1,ih eq.2]

theorem zmulR {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    Z xs f * a = Z xs (fun x => f x * a) := by
  induction xs with
  | nil => simp [Z]
  | cons x xs ih => rw [Z,Z,Int.add_mul,ih]

theorem zeroZ {α : Type} (xs : List α) : Z xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all [Z]

def balance (xs : List Nat) (m : Vector) (d : Nat) :=
  Z (events false d xs) (costAt false m d) - Z (events true d xs) (costAt true m d)

theorem balance_cons (x : Nat) (xs : List Nat) (m : Vector) :
    Z axes (balance (x::xs) m) = Z axes (net x) * rate m (site x) + Z axes (balance xs m) := by
  rw [zmulR,← zAdd]
  apply zcongr
  intro d hd
  rw [balance,balance,cost_cons hd,cost_cons hd,net,Int.sub_mul]
  omega

theorem coefficient {c} (h : profileOK c = true) (m : Vector) :
    y m c = (rate m (key c) : Int) := by
  rw [y,rate,(profile_info h).2.1,Int.natCast_mul,Int.natCast_ediv]
  rfl

theorem balance_all {cs xs} (ok : agrees cs xs = true) (check : ShapeOK cs) (m : Vector) :
    Z cs (fun c => stream (orderS c) * y m c) = Z axes (balance xs m) := by
  induction cs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact (zeroZ axes).symm
    | cons => simp [agrees] at ok
  | cons c cs ih =>
    cases xs with
    | nil => simp [agrees] at ok
    | cons x xs =>
      simp only [agrees,good,Bool.and_eq_true,beq_iff_eq] at ok
      rw [ShapeOK,List.forall_mem_cons] at check
      rw [Z,balance_cons,ih ok.2 check.2,ok.1.1.2,coefficient check.1.1,ok.1.1.1]

def transfers (xs : List Nat) (d : Nat) := (events true d xs).map (move d)
theorem price (d : Nat) (xs : List Nat) (m : Vector) :
    Z (xs.map (move d)) (fun x => flow x m) =
      Z xs (costAt false m d) - Z xs (costAt true m d) := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [List.map_cons,Z,ih,Z,Z]
    simp only [flow,move,orderGap,Int.mul_sub,costAt,endAt,ite_true,Bool.false_eq_true,ite_false]
    omega

theorem zFlat {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    Z (xs.flatMap g) f = Z xs (fun x => Z (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,zAppend,ih,Z]

theorem routes {v r t j u xs ts} (a : Bounds v r) (b : Checked r t j u)
    (empty : r.ord = []) (ok : Audited r.columns xs ts) (eq : ∀ d ∈ axes, same ts d = true) :
    Routes r := by
  have shape := layout a b
  have data := ok.spec.1
  refine ⟨axes.flatMap (transfers xs.flatten),?_,?_⟩
  · intro x hx
    obtain ⟨d,hd,h⟩ := List.mem_flatMap.mp hx
    obtain ⟨n,e,rfl⟩ := List.mem_map.mp h
    exact steps hd (ready data shape) (ok.balance eq hd) e
  · intro m
    rw [margin,empty,Z,Int.mul_zero,Int.sub_zero,balance_all data shape,zFlat]
    apply zcongr
    intro d hd
    rw [transfers,price,balance,ok.balance eq hd]
end EMC.U.Assembly.Transit
#print axioms EMC.U.Assembly.Transit.routes
