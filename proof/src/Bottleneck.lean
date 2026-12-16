import Budget
import OrderTables
namespace EMC.U.Projection
open Deadline Order
set_option maxHeartbeats 42000000
set_option maxRecDepth 8192
/-! For every block, all reserved subsets R, designated subsets A of R
and slices of the remaining list, moving undesignated reserved sites to
the beginning and designated sites to the end makes the union later. -/
def ins (x : Point) : Edge → Edge
  | [] => [x]
  | y :: ys => if x.val ≤ y.val then x :: y :: ys else y :: ins x ys
def sortedEdge : Edge → Edge
  | [] => []
  | x :: xs => ins x (sortedEdge xs)
def slice (xs : Edge) (i len : Nat) := (xs.drop i).take len
def localOut (b R A : Edge) (i len : Nat) : Edge :=
  sortedEdge (slice (b.filter fun z => !(R.contains z)) i len ++ A)
def envelope (b : Edge) (k f i len : Nat) : Edge :=
  sortedEdge (slice (slice b (k-f) (b.length-k)) i len ++ b.drop (b.length-f))

def localCheck (b : Edge) :=
  (List.range (b.length+1)).all fun k =>
  (picks b k).all fun R =>
  (List.range (k+1)).all fun f =>
  (picks R f).all fun A =>
  (List.range (b.length+1)).all fun i =>
  (List.range (b.length+1-i)).all fun len =>
    early (localOut b R A i len) (envelope b k f i len)

def physicalBlocks := (plan 0).map Prod.fst
theorem blockcheck0 : localCheck [0] = true := by decide +kernel
theorem blockcheck1 : localCheck [1] = true := by decide +kernel
theorem blockcheck2 : localCheck [2] = true := by decide +kernel
theorem blockcheck3 : localCheck [3, 4, 5, 6] = true := by decide +kernel
theorem blockcheck4 : localCheck [7, 8, 9, 10] = true := by decide +kernel
theorem blockcheck5 : localCheck [11, 12, 13, 14] = true := by decide +kernel
theorem blockcheck6 : localCheck [15, 16, 17, 18] = true := by decide +kernel
theorem blockcheck7 : localCheck [19, 20, 21, 22] = true := by decide +kernel
theorem blockcheck8 : localCheck [23, 24, 25, 26] = true := by decide +kernel
theorem blockcheck9 : localCheck [27, 28, 29, 30] = true := by decide +kernel
theorem blockcheck10 : localCheck [31, 32] = true := by decide +kernel
theorem allBlocks : physicalBlocks.all localCheck = true := by
  simp only [physicalBlocks,plan,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
    blockcheck0,blockcheck1,blockcheck2,blockcheck3,blockcheck4,blockcheck5,blockcheck6,blockcheck7,blockcheck8,blockcheck9,blockcheck10,Bool.true_and]
theorem local_dominance (b R A : Edge) (k f i len : Nat)
    (hb : b ∈ physicalBlocks) (hk : k ≤ b.length) (hr : R ∈ picks b k)
    (hf : f ≤ k) (ha : A ∈ picks R f) (sliceOk : i + len ≤ b.length) :
    Earlier (localOut b R A i len) (envelope b k f i len) := by
  have x := List.all_eq_true.mp allBlocks b hb
  simp only [localCheck,List.all_eq_true,List.mem_range] at x
  exact early_spec (x k (by omega) R hr f (by omega) A ha i (by omega) len (by omega))

structure Piece where
  b : Edge
  R : Edge
  A : Edge
  k : Nat
  f : Nat
  i : Nat
  len : Nat
  hb : b ∈ physicalBlocks
  hk : k ≤ b.length
  hr : R ∈ picks b k
  hf : f ≤ k
  ha : A ∈ picks R f
  sliceOk : i + len ≤ b.length

def pieceOut (p : Piece) := localOut p.b p.R p.A p.i p.len
def pieceCap (p : Piece) := envelope p.b p.k p.f p.i p.len

theorem bottleneck (ps : List Piece) : Earlier (ps.flatMap pieceOut) (ps.flatMap pieceCap) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact earlier_append (local_dominance p.b p.R p.A p.k p.f p.i p.len p.hb p.hk p.hr
      p.hf p.ha p.sliceOk) ih
end EMC.U.Projection
#print axioms EMC.U.Projection.allBlocks
#print axioms EMC.U.Projection.bottleneck
#check EMC.U.Projection.local_dominance
