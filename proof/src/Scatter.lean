import Sections
import Budget

/-! Uniformity of lifts under independent permutations inside each of
the eleven blocks. Slots refer to abstract positions in an allocation.
An output slot pattern can be any deterministic function of the input. -/
namespace EMC.U.Projection.Scatter
open Sampling Cuts.ProductAxis
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192

abbrev Layout := List Edge
abbrev Pattern := List (List Nat)
def permute (b : Edge) : List Edge :=
  match b with
  | [a,b,c,d] =>
    [[a,b,c,d],[a,b,d,c],[a,c,b,d],[a,c,d,b],[a,d,b,c],[a,d,c,b],
     [b,a,c,d],[b,a,d,c],[b,c,a,d],[b,c,d,a],[b,d,a,c],[b,d,c,a],
     [c,a,b,d],[c,a,d,b],[c,b,a,d],[c,b,d,a],[c,d,a,b],[c,d,b,a],
     [d,a,b,c],[d,a,c,b],[d,b,a,c],[d,b,c,a],[d,c,a,b],[d,c,b,a]]
  | [a,b] => [[a,b],[b,a]]
  | b => [b]
def draw (b : Edge) (x : List Nat) := norm (x.map (fun i => b.getD i 0))
def part (b : Edge) (k : Nat) := (permute b).length / (picks b k).length

def localCheck (b : Edge) := (permute b).all (fun a => a.isPerm b) &&
  (List.range (b.length+1)).all fun k =>
    (picks (List.range b.length) k).all fun x =>
      ((permute b).map (fun a => draw a x)).isPerm (copies (part b k) (picks b k))

def bs (p : Plan) := p.map Prod.fst
theorem blocks (k : Nat) : bs (plan k) = bs (plan 0) := by rfl
theorem allBlocks : (bs (plan 0)).all localCheck = true := by decide +kernel

def roll (p : Plan) := Var.grid ((bs p).map permute)
def draws := roll (plan 0)
theorem pos : 0 < draws.length := by
  have aux (xs : List Edge) : 0 < (Var.grid (xs.map permute)).length := by
    induction xs with
    | nil => decide +kernel
    | cons x xs ih =>
      rw [List.map_cons,Blocks.grid_size]
      apply Nat.mul_pos _ ih
      unfold permute
      split <;> simp
  exact aux _

def options (p : Plan) : List Pattern :=
  Var.grid (p.map fun s => picks (List.range s.1.length) s.2)
def out : Layout → Pattern → Edge
  | a::as', x::xs => draw a x ++ out as' xs
  | _, _ => []
def mult (p : Plan) := (p.map fun s => part s.1 s.2).prod

theorem single {b : Edge} {x : List Nat} {n : Nat}
    (good : localCheck b = true) (h : x ∈ picks (List.range b.length) n)
    (f : Edge → Nat) :
    total (permute b) (fun u => f (draw u x)) = part b n * total (picks b n) f := by
  have sub := (mem_picks _ _ _).mp h
  have len := sub.1.length_le
  rw [List.length_range,sub.2] at len
  have p := List.isPerm_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp
    ((Bool.and_eq_true _ _).mp good).2 n (List.mem_range.mpr (by omega))) x h)
  have e := Cuts.Coordinate.total_perm p f
  simpa only [Witness.total_map,copies,Draw.total_flat,const,List.length_range] using e

theorem average {p : Plan} {u : Pattern} (ok : (bs p).all localCheck = true)
    (h : u ∈ options p) (f : Edge → Nat) :
    total (roll p) (fun a => f (out a u)) = mult p * total (realize p) f := by
  induction p generalizing u f with
  | nil =>
    simp [options,Var.grid] at h
    subst u
    simp [roll,bs,Var.grid,out,mult,realize,total]
  | cons s p ih =>
    rcases s with ⟨b,n⟩
    simp only [bs,List.map_cons,List.all_cons,Bool.and_eq_true] at ok
    rw [options,List.map_cons,Var.grid] at h
    obtain ⟨x,hx,hxs⟩ := List.mem_flatMap.mp h
    obtain ⟨xs,hs,rfl⟩ := List.mem_map.mp hxs
    change total (Var.grid (permute b :: (bs p).map permute)) _ = _
    rw [Var.grid,Draw.total_flat]
    have step (a : Edge) : total ((Var.grid ((bs p).map permute)).map (a::·))
        (fun z => f (out z (x::xs))) =
        mult p * total (realize p) (fun e => f (draw a x ++ e)) := by
      rw [Witness.total_map]
      exact ih ok.2 hs (fun e => f (draw a x ++ e))
    rw [Sampling.congr _ (fun a _ => step a),Sampling.mul,
      single ok.1 hx (fun y => total (realize p) (fun e => f (y++e)))]
    simp only [mult,List.map_cons,List.prod_cons,realize,Draw.total_flat,Witness.total_map,
      Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm]

theorem uniform {k : Nat} {u : Pattern} (h : u ∈ options (plan k)) (f : Edge → Nat) :
    total draws (fun a => f (out a u)) = mult (plan k) * total (bucket k) f := by
  have eq : roll (plan k) = draws := by rw [roll,blocks]; rfl
  rw [← eq]
  exact average (by rw [blocks]; exact allBlocks) h f

theorem times {k : Nat} {u : Pattern} (h : u ∈ options (plan k)) :
    draws.length = mult (plan k) * (bucket k).length := by
  simpa only [const,Nat.mul_one] using uniform h (fun _ => 1)

theorem member {k : Nat} {u : Pattern} (h : u ∈ options (plan k))
    {a : Layout} (ha : a ∈ draws) : out a u ∈ bucket k := by
  let f := fun x : Edge => if decide (x ∈ bucket k) then 0 else 1
  have sum := uniform h f
  have zero : total (bucket k) f = 0 := by
    rw [Sampling.congr _ (g:=fun _ => 0) (fun x hx => by simp [f,hx]),const,Nat.mul_zero]
  rw [zero,Nat.mul_zero] at sum
  have aux (l : List Layout) (hmem : a ∈ l)
      (z : total l (fun x => f (out x u)) = 0) : f (out a u) = 0 := by
    induction l with
    | nil => simp at hmem
    | cons x l ih =>
      rw [total] at z
      rcases List.mem_cons.mp hmem with rfl|e
      · omega
      · exact ih e (by omega)
  simpa [f] using aux draws ha sum
end EMC.U.Projection.Scatter
#print axioms EMC.U.Projection.Scatter.uniform
#print axioms EMC.U.Projection.Scatter.member
