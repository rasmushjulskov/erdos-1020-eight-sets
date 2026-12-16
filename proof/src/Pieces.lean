import CoeffSound
namespace EMC.U.Cuts.Account
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

def Frames (t : Nat) (b : Bool) (cs : List Cut) (xs : Terms) :=
  ∀ m, total m (reduce t b cs) = total m xs
def Lines (cs : List (List Nat)) (xs : Terms) :=
  ∀ m, total m (columns cs) = total m xs
theorem frame {t b cs xs} (h : (reduce t b cs == xs) = true) : Frames t b cs xs :=
  fun _ => congrArg _ (eq_of_beq h)
theorem lines {cs xs} (h : (columns cs == xs) = true) : Lines cs xs :=
  fun _ => congrArg _ (eq_of_beq h)

theorem frameAdd {t b c d x y z} (hx : Frames t b c x) (hy : Frames t b d y)
    (hz : (plus x y == z) = true) : Frames t b (c++d) z := by
  intro m
  rw [← eq_of_beq hz,plus_total,← hx m,← hy m]
  simp only [reduce,combine_total,List.flatMap_append,zAppend]

theorem linesAdd {c d x y} (hx : Lines c x) (hy : Lines d y) :
    Lines (c++d) (x++y) := by
  intro m
  rw [append,← hx m,← hy m]
  simp only [columns,List.flatMap_append,append]

theorem finish {r : Cert} {v : Region} {t : Nat} {b : Bool} {cs : List Cut} {x y}
    (ok : Bounds v r) (rhs : Z r.variance stream = Z cs (fee t b))
    (hf : Frames t b cs x) (hl : Lines r.columns y)
    (eq : (x == y) = true) : transpose r t b cs :=
  agree ok rhs fun m => by rw [hf m,hl m,eq_of_beq eq]

def readEntries : List Nat → Terms
  | [] => []
  | v::vs => (v % 8589934592, ((v / 8589934592 : Nat) : Int) - 1208925819614629174706176) :: readEntries vs
end EMC.U.Cuts.Account
