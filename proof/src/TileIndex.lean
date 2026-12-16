import Tile
namespace EMC.U.Cuts.ProductAxis
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def block (i : Nat) := ((plan 0)[i]?.getD ([],0)).1

def decode (n : Nat) : Tile :=
  let d := n/64
  ⟨d,block (src d),block (dst d),n/8%8,n%8⟩

def number (k d : Nat) := d*64 + digit k (src d)*8 + digit k (dst d)

def atKey (k d : Nat) := decode (number k d)

theorem direction (k d : Nat) : (atKey k d).d = d := by
  change (d*64 + digit k (src d)*8 + digit k (dst d))/64 = d
  unfold digit
  omega

inductive Index where
  | leaf : List Nat → Index
  | join : Nat → Index → Index → Index

def Index.member : Index → Nat → Bool
  | .leaf xs, i => xs.contains i
  | .join k l r, i => if i < k then l.member i else r.member i

def Verified (u : Index) : Prop := ∀ n, u.member n = true → (decode n).Good

theorem leaf {xs : List Nat} (h : xs.all (fun n => (decode n).check) = true) :
    Verified (.leaf xs) :=
  fun _ m => Tile.spec (List.all_eq_true.mp h _ (List.contains_iff_mem.mp m))

theorem join {l r : Index} (k : Nat) (a : Verified l) (b : Verified r) :
    Verified (.join k l r) := by
  intro n h
  rw [Index.member] at h
  split at h
  · exact a n h
  · exact b n h
end EMC.U.Cuts.ProductAxis
