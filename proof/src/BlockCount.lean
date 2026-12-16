import LayoutWord

/-! Count the selections from optional labels, given a number of
mandatory points in each block. Tables are indexed by the number of
optional labels still to choose. The output is packed in base 2^64. -/
namespace EMC.U.Projection.Concrete.Blocks
open Sampling
set_option maxHeartbeats 6300000
set_option maxRecDepth 8192
structure Tile where
  lane : Lane
  pool : Edge
  used : Nat

def lanes (ts : List Tile) := ts.map Tile.lane
def free (ts : List Tile) := ts.flatMap Tile.pool
def load (ts : List Tile) := total ts Tile.used
def paid (ts : List Tile) := total ts (fun t => t.used*t.lane.coin)
def legal (t : Tile) := decide (t.used+t.pool.length ≤ t.lane.width) &&
  t.pool.all (fun x => unit x == t.lane.coin)
def good (ts : List Tile) := ts.all legal

def entry (t : Tile) (next : Nat → Nat) (n r : Nat) :=
  total (ways t.pool r) fun k =>
    (binom t.pool.length k * next (r-k)) <<< (64 * skip t.lane n (t.used+k))

def memo (f : Nat → Nat) : Nat → Nat :=
  let v := (List.range 9).map f
  fun i => v.getD i 0
theorem memo_eq (f : Nat → Nat) {i : Nat} (h : i ≤ 8) : memo f i = f i := by
  have z : i < (List.range 9).length := by simp; omega
  simp [memo,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem z]

def packedCount : List Tile → Nat → Nat
  | [],r => if r = 0 then 1 else 0
  | t::ts,r => entry t (memo (packedCount ts)) (load (t::ts)+r) r

theorem unit_sum {t : Tile} (ht : legal t = true) {x : Edge} {k : Nat}
    (hx : x ∈ picks t.pool k) : code x = k*t.lane.coin := by
  obtain ⟨sub,len⟩ := (mem_picks _ _ _).mp hx
  have h := (Bool.and_eq_true_iff.mp ht).2
  rw [code,Sampling.congr _ (g:=fun _ => t.lane.coin) (fun a ha =>
    eq_of_beq (List.all_eq_true.mp h a (sub.subset ha))),Sampling.const,len]

theorem scale (a b c d : Nat) :
    a * (b <<< (64*(c+d))) = ((a*b) <<< (64*c)) * 2^(64*d) := by
  simp only [Nat.mul_add,Nat.pow_add,Nat.shiftLeft_eq,Nat.mul_assoc]

theorem score {ts : List Tile} (v : checked (lanes ts) = true) (h : good ts = true)
    (nd : (free ts).Nodup) {r : Nat} (hn : load ts+r ≤ 8)
    {price : Nat → Nat} {d : Nat} (loc : Located price (codes (lanes ts) (load ts+r)) d) :
    total (picks (free ts) r) (fun y => price (paid ts + code y)) =
    packedCount ts r <<< (64*d) := by
  induction ts generalizing r price d with
  | nil =>
    cases r with
    | zero =>
      have e := loc 0 0 rfl
      change price 0 + 0 = 1 <<< (64*d)
      simpa only [Nat.zero_add,Nat.add_zero] using e
    | succ r => simp [free,picks,packedCount,Nat.shiftLeft_eq,total]
  | cons t ts ih =>
    have step : checked (t.lane::lanes ts) = true := v
    have v' : checked (lanes ts) = true := (Bool.and_eq_true_iff.mp step).1
    obtain ⟨tgood,h'⟩ : legal t = true ∧ good ts = true := Bool.and_eq_true_iff.mp h
    have width := of_decide_eq_true (Bool.and_eq_true_iff.mp tgood).1
    have split : free (t::ts) = t.pool ++ free ts := List.flatMap_cons
    rw [split] at nd ⊢
    rw [← perm_total (split_picks nd r),sum_over,packedCount,entry,Nat.shiftLeft_eq]
    let n := load (t::ts) + r
    have nl : n = t.used+load ts+r := rfl
    have dist {α : Type} (xs : List α) (f : α → Nat) (a : Nat) :
        total xs f * a = total xs (fun x => f x * a) := by
      induction xs with
      | nil => simp [total]
      | cons x xs ih => rw [total,Nat.add_mul,ih,total]
    rw [dist]
    apply Sampling.congr
    intro k hk
    obtain ⟨kl,kr⟩ := way.mp hk
    have ok : t.used+k ∈ digits t.lane n := by
      rw [digits,List.mem_range]; omega
    let pay := fun a => price ((t.used+k)*t.lane.coin+a)
    have sub : Located pay (codes (lanes ts) (load ts+(r-k))) (skip t.lane n (t.used+k)+d) := by
      have e : load ts+(r-k) = n-(t.used+k) := by omega
      rw [e]
      exact child step hn ok loc
    have bound : load ts+(r-k) ≤ 8 := by change n ≤ 8 at hn; omega
    have subscore := ih v' h' (List.nodup_append.mp nd).2.1 bound sub
    have each (x : Edge) (hx : x ∈ picks t.pool k) :
        total ((picks (free ts) (r-k)).map (x ++ ·)) (fun y => price (paid (t::ts)+code y)) =
        total (picks (free ts) (r-k)) (fun y => pay (paid ts+code y)) := by
      rw [Witness.total_map]
      apply Sampling.congr
      intro y _
      change price (t.used*t.lane.coin+paid ts + total (x++y) unit) = price _
      rw [Witness.total_append,show total x unit = _ from unit_sum tgood hx,Nat.add_mul]
      unfold code
      congr 1
      omega
    rw [joinLayer,sum_over,Sampling.congr _ each,Sampling.const,picks_length,subscore,
      memo_eq _ (by omega),scale]
end EMC.U.Projection.Concrete.Blocks
#print axioms EMC.U.Projection.Concrete.Blocks.score
