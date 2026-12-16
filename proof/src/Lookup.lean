import BoxSound
namespace EMC.U
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
/-! Proof-carrying lookup tables. A table digit is a count of physical
local choices. It is checked against the entire corresponding powerset
slice by the kernel. Unexpected indices fall back to counting directly. -/
def layout := (plan 0).map Prod.fst

def digit (t q k : Nat) := (t >>> (3*(8*q+k))) % 8

def localCount (p : Test) (b : Edge) (q k : Nat) :=
  ((picks b k).filter (accept p q b)).length

def localCheck (p : Test) (b : Edge) (t : Nat) : Bool :=
  (List.range 9).all fun q => (List.range 8).all fun k =>
    digit t q k == localCount p b q k

def validTable (p : Test) : List Edge → List Nat → Bool
  | [], [] => true
  | b::bs, t::ts => localCheck p b t && validTable p bs ts
  | _, _ => false

def runTable (p : Test) : List Nat → Nat → Plan → Nat
  | t::ts, q, (b,k)::bs =>
    (if q < 9 && k < 8 then digit t q k else localCount p b q k) *
      runTable p ts (q+k) bs
  | _, q, bs => ways p q bs

theorem runTable_correct (p : Test) (ts : List Nat) (q : Nat) (bs : Plan)
    (ok : validTable p (bs.map Prod.fst) ts = true) :
    runTable p ts q bs = ways p q bs := by
  induction bs generalizing q ts with
  | nil => cases ts <;> rfl
  | cons s bs ih =>
    rcases s with ⟨b,k⟩
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [List.map_cons,validTable,Bool.and_eq_true] at ok
      rw [runTable,ways,ih _ _ ok.2]
      congr 1
      split
      · rename_i h
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp ok.1 _ (List.mem_range.mpr h.1))
          _ (List.mem_range.mpr h.2))
      · rfl

structure Table (p : Test) where
  data : List Nat
  ok : validTable p layout data = true

def lookup {p : Test} (t : Table p) (k : Nat) := runTable p t.data 0 (plan k)

theorem lookup_eq {p : Test} (t : Table p) (k : Nat) : lookup t k = num p k :=
  runTable_correct _ _ _ _ t.ok

end EMC.U
#print axioms EMC.U.lookup_eq
