import Envelope
import Inventory

/-! Construct the requested recipes. The choices of column and pattern
disappear from the numerical conditions because the key of the tag is
the code of the physical output before shuffling. -/
namespace EMC.U.Projection.Concrete
open Sampling Scatter Pricing Assembly
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
variable {n r : Nat} {f : Frame n} {C : Cert} {t j : Int} {ub : Nat}
  (ok : Checked C t j ub) (hc : Correct C) (h : Valid r f)

def Encodes (C : Cert) (x : Edge) (z : Nat × Pattern) : Prop :=
  z.1 ∈ C.columns.flatten ∧ key z.1 = code x ∧ z.2 ∈ options (plan (key z.1)) ∧
  ∀ a : Shuffle, (out a.val z.2).Perm (x.map (motion a).act.go)

include ok hc h in
theorem encoded (u : Small n) :
    ∃ z, u ∈ ground n r → Encodes C (output f u) z := by
  by_cases hu : u ∈ ground n r
  · obtain ⟨c,mem,hit⟩ := cover ok hc (output_valid h hu).1
    obtain ⟨pat,hp,w⟩ := pattern_exists (p:=plan (key c)) hit
    refine ⟨(c,pat),fun _ => ⟨mem,((profile_info (hc c mem)).2.2 _ hit).2.symm,hp,?_⟩⟩
    intro a
    have e := w (motion a).act.go
    rw [blocks,motion_spec] at e
    exact e
  · exact ⟨(0,[]),fun a => False.elim (hu a)⟩

noncomputable def recipe : Recipe C n r where
  tag u := (Classical.choose (encoded ok hc h u)).1
  pick u := (Classical.choose (encoded ok hc h u)).2
  valid u hu := (Classical.choose_spec (encoded ok hc h u) hu).1
  pattern u hu := (Classical.choose_spec (encoded ok hc h u) hu).2.2.1
  rename a := renamed (ordering (motion a) h)
  reorder a := rename_perm _ _
  budget a := budget (motion a) (ordering (motion a) h) h
  trace a u hu := by
    let q := ordering (motion a) h
    have hv : renamed q u ∈ ground n r :=
      (rename_perm q r).mem_iff.mp (List.mem_map_of_mem hu)
    exact trace (motion a) q h hu ((Classical.choose_spec (encoded ok hc h _) hv).2.2.2 a)

def multiplicity (r : Nat) (f : Frame n) (k : Nat) :=
  ((ground n r).filter (fun u => decide (code (output f u) = k))).length

theorem computed (c : Nat) :
    freq (recipe ok hc h) c = multiplicity r f (key c) := by
  apply congrArg List.length
  apply List.filter_congr
  intro u hu
  have e : key ((recipe ok hc h).tag u) = code (output f u) :=
    (Classical.choose_spec (encoded ok hc h u) hu).2.1
  rw [e]

theorem six_valid (i : Nat) : Valid 6 (sixAt i) :=
  good_valid ((Bool.and_eq_true _ _).mp (sixChecked i)).1
theorem seven_valid (i : Nat) : Valid 7 (sevenAt i) :=
  good_valid (sevenChecked i)

noncomputable def book : Book C where
  six i := recipe ok hc (six_valid i)
  seven i := recipe ok hc (seven_valid i)

theorem book_cap (i : Nat) (a : Shuffle) :
    capCheck (((book ok hc).six i).budget a) (unpack (sixAt i).cap) = true :=
  checked_cap (motion a) (six_valid i) ((Bool.and_eq_true _ _).mp (sixChecked i)).2

theorem caps_proved {x : Entry} (e : connected x = true) :
    caps (book ok hc) x.id x.kind := by
  rcases x with ⟨i,a,k⟩
  cases k with
  | seven | six => trivial
  | anchor b | quoteAt b =>
    simp only [connected,Bool.and_eq_true,beq_iff_eq] at e
    intro s
    rw [← e.2]
    exact book_cap ok hc i s

def hits (x : Entry) (k : Nat) : Int :=
  match x.kind with
  | .seven => (x.a : Int) * multiplicity 7 (sevenAt x.id) k
  | .six | .anchor _ => (x.a : Int) * multiplicity 6 (sixAt x.id) k
  | .quoteAt i => (x.a : Int) * multiplicity 6 (sixAt x.id) k +
      if k = (atQuote i).key then surcharge x.a i else 0

theorem hit_count (x : Entry) (c : Nat) :
    contribution (book ok hc) x c = hits x (key c) := by
  rcases x with ⟨i,a,k⟩
  cases k <;> simp only [contribution,hits,book,computed]

def Exact (C : Cert) (xs : List Entry) : Prop :=
  ∀ c ∈ C.columns.flatten, stream (liftS c) = Z xs (fun x => hits x (key c))

include ok hc in
theorem sufficient {xs : List Entry} (conn : xs.all connected = true)
    (num : Exact C xs) : Coefficients C xs := by
  refine ⟨book ok hc,fun x hx => caps_proved ok hc (List.all_eq_true.mp conn x hx),?_⟩
  intro c mem
  rw [num c mem]
  exact z_equal _ (fun x _ => (hit_count ok hc x c).symm)
end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.recipe
#print axioms EMC.U.Projection.Concrete.caps_proved
#print axioms EMC.U.Projection.Concrete.sufficient
