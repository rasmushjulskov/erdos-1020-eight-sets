import Digits
import CoeffSound

/-! A finite criterion for all of the coefficients, phrased in terms of
counts of deterministic tags before randomization.  Each premium is
credited once at its canonical profile. -/
namespace EMC.U.Projection.Pricing
open Assembly Scatter
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
variable {C : Cert} {t j : Int} {ub n r : Nat} {α β : Type}

theorem z_equal (xs : List α) {f g : α → Int}
    (h : ∀ i ∈ xs, f i = g i) : Z xs f = Z xs g :=
  Int.le_antisymm (zMono _ (fun i hi => Int.le_of_eq (h i hi)))
    (zMono _ (fun i hi => Int.le_of_eq (h i hi).symm))

theorem exchange (xs : List α) (ys : List β) (f : α → β → Int) :
    Z xs (fun x => Z ys (f x)) = Z ys (fun y => Z xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = Z ys (fun _ => 0)
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [Z,Int.zero_add]; exact ih
  | cons a xs ih => simp only [Z,ih,zAdd]

theorem right_mul (xs : List α) (f : α → Int) (k : Int) :
    Z xs f * k = Z xs (fun x => f x * k) := by
  rw [Int.mul_comm,← zMul]
  exact z_equal xs fun _ _ => Int.mul_comm _ _

theorem quote_in (h : Checked C t j ub) (hc : Correct C) (i : Nat) :
    ∃ c ∈ C.columns.flatten, key c = (atQuote i).key := by
  have pos := (quote_ok i).2.1.2.1
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  obtain ⟨c,mem,hit⟩ := cover h hc ((quote_ok i).2.1.1 _ hx)
  exact ⟨c,mem,(((profile_info (hc c mem)).2.2 x hit).2.symm.trans
    ((code_realized (uniform_plan _) hx).trans (canonical_at i)))⟩

theorem locate {cs : List Nat} (sorted : cs.Pairwise (fun c d => key c < key d))
    {k : Nat} (found : ∃ c ∈ cs, key c = k) (v : Int) (m : Vector) :
    Z cs (fun c => (if key c = k then v else 0) * (rate m (key c) : Int)) =
      v * rate m k := by
  induction cs with
  | nil => simp at found
  | cons c cs ih =>
    obtain ⟨lt,pw⟩ := List.pairwise_cons.mp sorted
    rw [Z]
    by_cases eq : key c = k
    · have zero (xs : List Nat) (ne : ∀ d ∈ xs, key d ≠ k) :
          Z xs (fun d => (if key d = k then v else 0) * (rate m (key d) : Int)) = 0 := by
        induction xs with
        | nil => rfl
        | cons d ds rest =>
          rw [Z,ite_eq_right (ne d (by simp)),Int.zero_mul,Int.zero_add]
          exact rest (fun x hx => ne x (List.mem_cons_of_mem _ hx))
      rw [zero cs (fun d hd => by have := lt d hd; omega),eq]
      simp
    · obtain ⟨d,hd,hk⟩ := found
      have tail : d ∈ cs := (List.mem_cons.mp hd).resolve_left (by rintro rfl; contradiction)
      rw [ite_eq_right eq,Int.zero_mul,Int.zero_add]
      exact ih pw ⟨d,tail,hk⟩

theorem base_total (hc : Correct C) (R : Recipe C n r) (a : Nat) (m : Vector) :
    Z C.columns.flatten (fun c => ((a : Int) * freq R c) * (rate m (key c) : Int)) =
      (a : Int) * amount (terms R) m := by
  simp only [Int.mul_assoc,zMul,amount,terms,Witness.total_map]
  apply congrArg ((a : Int) * ·)
  rw [to_sum,← zNat]
  apply z_equal
  intro c h
  have len := (profile_info (hc _ h)).2.1
  simp only [rate,len,common,Int.natCast_mul,Int.mul_assoc]

def surcharge (a i : Nat) : Int :=
  let q := atQuote i
  Cuts.up (1540*(a : Int)*q.volume) q.count

def contribution (B : Book C) (e : Entry) (c : Nat) : Int :=
  match e.kind with
  | .seven => (e.a : Int) * freq (B.seven e.id) c
  | .six | .anchor _ => (e.a : Int) * freq (B.six e.id) c
  | .quoteAt i => (e.a : Int) * freq (B.six e.id) c +
    if key c = (atQuote i).key then surcharge e.a i else 0

theorem entry_total (h : Checked C t j ub) (hc : Correct C) (B : Book C)
    (e : Entry) (m : Vector) :
    Z C.columns.flatten (fun c => contribution B e c * (rate m (key c) : Int)) =
      linear B e.id e.a e.kind m := by
  rcases e with ⟨id,a,k⟩
  cases k with
  | seven => exact base_total hc (B.seven id) a m
  | six | anchor _ => exact base_total hc (B.six id) a m
  | quoteAt i =>
    obtain ⟨_,parts⟩ := h.parts
    simp only [contribution,Int.add_mul,zAdd]
    rw [base_total hc,locate parts.spec.1.2.2 (quote_in h hc i)]
    rfl

def Coefficients (C : Cert) (xs : List Entry) : Prop :=
  ∃ B : Book C, (∀ x ∈ xs, caps B x.id x.kind) ∧
    ∀ c ∈ C.columns.flatten, stream (liftS c) = Z xs (fun x => contribution B x c)

theorem sufficient {xs : List Entry} (h : Checked C t j ub) (hc : Correct C)
    (p : Coefficients C xs) : Pending C xs := by
  obtain ⟨B,hcap,hs⟩ := p
  refine ⟨B,hcap,?_⟩
  intro m
  let f := fun (c : Nat) (x : Entry) => contribution B x c * (rate m (key c) : Int)
  calc
    _ = Z C.columns.flatten (fun c => Z xs (f c)) := by
      apply z_equal
      intro c a
      rw [hs c a,Cuts.Account.y_rate m (hc c a),right_mul]
    _ = _ := by
      rw [exchange]
      exact z_equal xs fun x _ => entry_total h hc B x m

end EMC.U.Projection.Pricing
#print axioms EMC.U.Projection.Pricing.sufficient
