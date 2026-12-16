import Transit
namespace EMC.U.Assembly.Transit
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false
abbrev Ledger := Nat → Channel

def collectTapes : List Ledger → Nat → Channel
  | [], _ => ⟨⟨0,1⟩,⟨0,1⟩⟩
  | t::ts, d =>
    let rear := collectTapes ts d
    ⟨append (t d).debit rear.debit,append (t d).credit rear.credit⟩

def same (ts : List Ledger) (d : Nat) :=
  let c := collectTapes ts d
  c.debit.word == c.credit.word && c.debit.factor == c.credit.factor

inductive Audited : List (List Nat) → List (List Nat) → List Ledger → Prop where
  | nil : Audited [] [] []
  | cons {c x t cs xs ts} : audit c x t = true → Audited cs xs ts → Audited (c::cs) (x::xs) (t::ts)

theorem agrees_append {c x cs xs} (h : agrees c x = true) (hr : agrees cs xs = true) :
    agrees (c ++ cs) (x ++ xs) = true := by
  induction c generalizing x with
  | nil => cases x <;> simp_all [agrees] 
  | cons a as ih =>
    cases x with
    | nil => simp [agrees] at h
    | cons b bs =>
      rw [agrees,Bool.and_eq_true] at h
      rw [List.cons_append,List.cons_append,agrees,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩

theorem events_append (b : Bool) (d : Nat) (xs ys : List Nat) :
    events b d (xs ++ ys) = events b d xs ++ events b d ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,events,events,ih]
    split <;> rfl

theorem encode_append (xs ys : List Nat) :
    encode (xs ++ ys) = encode xs + B^xs.length * encode ys := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    rw [List.cons_append,encode,ih,encode,List.length_cons,Nat.pow_succ,Nat.mul_add,
      Nat.mul_assoc, Nat.add_assoc,Nat.mul_left_comm (B^xs.length)]

theorem tape_append (xs ys : List Nat) :
    tape (xs ++ ys) = append (tape xs) (tape ys) := by
  simp only [tape,append,encode_append,List.length_append,Nat.pow_add]

theorem tape_match {xs t} (ok : matchTape xs t = true) : tape xs = t := by
  cases t
  simp only [matchTape,Bool.and_eq_true,beq_iff_eq] at ok
  simp only [tape,ok.1,ok.2]

theorem Audited.spec {css xss ts} (ok : Audited css xss ts) :
    agrees css.flatten xss.flatten = true ∧
    ∀ d ∈ axes, tape (events true d xss.flatten) = (collectTapes ts d).debit ∧
      tape (events false d xss.flatten) = (collectTapes ts d).credit := by
  induction ok with
  | nil => exact ⟨rfl,fun _ _ => ⟨rfl,rfl⟩⟩
  | @cons c x t cs xs tail h _ ih =>
    rw [audit,Bool.and_eq_true] at h
    rw [List.flatten_cons,List.flatten_cons]
    refine ⟨agrees_append h.1 ih.1,?_⟩
    intro d hd
    have now := List.all_eq_true.mp h.2 d hd
    rw [report,Bool.and_eq_true] at now
    rw [events_append,events_append,tape_append,tape_append,tape_match now.1,tape_match now.2,
        (ih.2 d hd).1,(ih.2 d hd).2]
    exact ⟨rfl,rfl⟩

theorem end_small {d} (hd : d ∈ axes) (b : Bool) (x : Nat) : endKey b x d < 8589934592 := by
  have bound : delta d < 4294967296 := by
    have all : axes.all (fun d => decide (delta d < 4294967296)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all d hd)
  have low : site x < 4294967296 := Nat.mod_lt _ (by decide)
  unfold endKey
  split <;> omega

theorem ticket_small {d} (hd : d ∈ axes) (b : Bool) (x : Nat) : ticket b x d < B := by
  have h := end_small hd b x
  have small : amountAt b x d < 18446744073709551616 := Nat.mod_lt _ (by decide)
  unfold ticket B
  omega

theorem member {b d xs n} (e : n ∈ events b d xs) :
    ∃ x ∈ xs, amountAt b x d ≠ 0 ∧ n = ticket b x d := by
  induction xs with
  | nil => simp [events] at e
  | cons x xs ih =>
    rw [events] at e
    split at e
    · obtain ⟨y,h,g,r⟩ := ih e
      exact ⟨y,List.mem_cons_of_mem _ h,g,r⟩
    · rename_i h
      rcases List.mem_cons.mp e with rfl|e
      · exact ⟨x,by simp,fun eq => h (beq_iff_eq.mpr eq),rfl⟩
      · obtain ⟨y,h,g,r⟩ := ih e
        exact ⟨y,List.mem_cons_of_mem _ h,g,r⟩

theorem tape_inj {xs ys} (a : ∀ n ∈ xs, n < B) (b : ∀ n ∈ ys, n < B)
    (h : tape xs = tape ys) : xs = ys := by
  have base : 1 < B := by decide +kernel
  have sz : xs.length = ys.length := (Nat.pow_right_inj base).mp (congrArg Tape.factor h)
  have eq : encode xs = encode ys := congrArg Tape.word h
  clear h
  induction xs generalizing ys with
  | nil => simpa [eq_comm] using sz
  | cons x xs ih =>
    cases ys with
    | nil => simp at sz
    | cons y ys =>
      rw [List.forall_mem_cons] at a b
      have hh := congrArg (· % B) eq
      simp only [encode,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.1,Nat.mod_eq_of_lt b.1] at hh
      subst y
      simp only [encode,Nat.add_right_inj] at eq
      exact congrArg (x :: ·) (ih a.2 b.2 (by simpa using sz) (Nat.eq_of_mul_eq_mul_left (by omega) eq))

theorem Audited.balance {css xss ts} (ok : Audited css xss ts) (eq : ∀ d ∈ axes, same ts d = true)
    {d} (hd : d ∈ axes) : events true d xss.flatten = events false d xss.flatten := by
  have small (b : Bool) : ∀ n ∈ events b d xss.flatten, n < B := by
    intro n e
    obtain ⟨x,_,_,rfl⟩ := member e
    exact ticket_small hd b x
  apply tape_inj (small true) (small false)
  rw [(ok.spec.2 d hd).1,(ok.spec.2 d hd).2]
  have h := eq d hd
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  have e := congr (congrArg Tape.mk h.1) h.2
  exact e
end EMC.U.Assembly.Transit
