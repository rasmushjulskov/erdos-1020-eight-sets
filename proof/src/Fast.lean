import Tables
namespace EMC.U
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def deadP (k : Nat) :=
  lookup tabp1 k + lookup tabp2 k - lookup tabp12 k + lookup tabp3 k -
  (lookup tabp13 k + lookup tabp23 k - lookup tabp123 k)

def deadQ (k : Nat) :=
  lookup tabq1 k + lookup tabq2 k - lookup tabq12 k + lookup tabq3 k -
  (lookup tabq13 k + lookup tabq23 k - lookup tabq123 k)

def lowFast : Region → Nat → Nat
  | .p1, k => deadP k
  | .q1, k => max (lookup tabpl k) (deadQ k)
  | .q0high, k | .q0low, k => lookup tabpl k + lookup tabql k - lookup tabpq k

def liveFast : Region → Nat → Nat
  | .p1, k => lookup tabpb k
  | .q1, k => lookup tabqb k
  | .q0high, k => lookup tabeb k
  | .q0low, k => max (lookup tabxb k) (lookup tabeb k)

def fastOK (v : Region) (c : Nat) :=
  profileOK c && (lo c == 0 || decide (lo c ≤ lowFast v (key c))) &&
    (hi c == wt c || decide (wt c ≤ hi c + liveFast v (key c)))

theorem bool_inter (a b c : Test) : both (both a c) (both b c) = both (both a b) c := by
  funext z n
  simp only [both]
  cases a z n <;> cases b z n <;> cases c z n <;> rfl

theorem fast_eq (v : Region) (c : Nat) : fastOK v c = colOK v c := by
  have low : lowFast v (key c) = lower v (key c) := by
    cases v <;> simp only [lowFast,lower,deadP,deadQ,dead,any3,either,lookup_eq,bool_inter]
  have high : liveFast v (key c) = live v (key c) := by
    cases v <;> simp only [liveFast,live,lookup_eq]
  rw [fastOK,colOK,low,high]

theorem checkColumn {v : Region} {xs : List Nat} (h : xs.all (fastOK v) = true) :
    ∀ c ∈ xs, colOK v c = true := by
  intro c hc
  rw [← fast_eq]
  exact List.all_eq_true.mp h c hc

inductive AllOK (v : Region) : List (List Nat) → Prop where
  | nil : AllOK v []
  | cons {xs xss} : xs.all (fastOK v) = true → AllOK v xss → AllOK v (xs::xss)

theorem AllOK.spec {v : Region} {xss} (h : AllOK v xss) :
    ∀ c ∈ xss.flatten, colOK v c = true := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro c hc
    rw [List.flatten_cons,List.mem_append] at hc
    exact hc.elim (checkColumn h c) (ih c)

end EMC.U
#print axioms EMC.U.fast_eq
