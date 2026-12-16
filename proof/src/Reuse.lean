import Fast
namespace EMC.U
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
/- The Q-absent leaves share their lower counts. Check the equality
of every key, weight and lower count, and verify X for every tightened
upper endpoint. -/
def supplement (c d : Nat) :=
  key c == key d && wt c == wt d && lo c == lo d &&
    (hi d == wt d || decide (wt d ≤ hi d + lookup tabxb (key d)))

theorem supplement_spec {c d : Nat} (ok : supplement c d = true)
    (h : colOK .q0high c = true) : colOK .q0low d = true := by
  simp only [supplement,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨k,w⟩,l⟩,upper⟩ := ok
  simp only [colOK,Bool.and_eq_true] at h ⊢
  obtain ⟨⟨a,b⟩,_⟩ := h
  refine ⟨⟨?_,?_⟩,?_⟩
  · unfold profileOK at a ⊢
    rw [k,w] at a
    exact a
  · rw [← l,← k,lower]
    rw [lower] at b;exact b
  · rw [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
    rcases upper with eq | le
    · exact Or.inl eq
    · rw [lookup_eq] at le
      exact Or.inr (Nat.le_trans le (Nat.add_le_add_left (Nat.le_max_left _ _) _))

def additions : List Nat → List Nat → Bool
  | [], [] => true
  | c::cs, d::ds => supplement c d && additions cs ds
  | _, _ => false

theorem additions_spec {cs ds} (eq : additions cs ds = true)
    (h : ∀ c ∈ cs, colOK .q0high c = true) :
    ∀ d ∈ ds, colOK .q0low d = true := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all [additions]
  | cons c cs ih =>
    cases ds with
    | nil => simp
    | cons d ds =>
      rw [additions,Bool.and_eq_true] at eq
      rw [List.forall_mem_cons] at h ⊢
      exact ⟨supplement_spec eq.1 h.1,ih eq.2 h.2⟩

inductive Additions : List (List Nat) → List (List Nat) → Prop where
  | nil : Additions [] []
  | cons {xs ys xss yss} : additions xs ys = true → Additions xss yss →
      Additions (xs::xss) (ys::yss)

theorem Additions.spec {xss yss} (h : Additions xss yss)
    (ok : ∀ c ∈ xss.flatten, colOK .q0high c = true) :
    ∀ d ∈ yss.flatten, colOK .q0low d = true := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [List.flatten_cons,List.forall_mem_append] at ok ⊢
    exact ⟨additions_spec h ok.1,ih ok.2⟩
end EMC.U
#print axioms EMC.U.Additions.spec
