import Fast
namespace EMC.U
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def same (c d : Nat) :=
  key c == key d && wt c == wt d && lo c == lo d && hi c == hi d

def equalHeaders : List Nat → List Nat → Bool
  | [], [] => true
  | c::cs, d::ds => same c d && equalHeaders cs ds
  | _, _ => false

theorem same_col {c d : Nat} (h : same c d = true) (v : Region) :
    colOK v c = colOK v d := by
  simp only [same,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨k,w⟩,l⟩,u⟩ := h
  unfold colOK profileOK
  rw [k,w,l,u]

theorem same_bounds {cs ds} (eq : equalHeaders cs ds = true)
    (v : Region) (h : ∀ c ∈ cs, colOK v c = true) :
    ∀ d ∈ ds, colOK v d = true := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp_all [equalHeaders]
  | cons c cs ih =>
    cases ds with
    | nil => simp
    | cons d ds =>
      rw [equalHeaders,Bool.and_eq_true] at eq
      rw [List.forall_mem_cons] at h ⊢
      exact ⟨(same_col eq.1 v).symm.trans h.1,ih eq.2 h.2⟩

inductive SameParts : List (List Nat) → List (List Nat) → Prop where
  | nil : SameParts [] []
  | cons {xs ys xss yss} : equalHeaders xs ys = true → SameParts xss yss →
      SameParts (xs::xss) (ys::yss)

theorem SameParts.spec {xss yss} (h : SameParts xss yss) {v : Region}
    (ok : ∀ c ∈ xss.flatten, colOK v c = true) :
    ∀ d ∈ yss.flatten, colOK v d = true := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [List.flatten_cons,List.forall_mem_append] at ok ⊢
    exact ⟨same_bounds h v ok.1,ih ok.2⟩
end EMC.U
#print axioms EMC.U.SameParts.spec
