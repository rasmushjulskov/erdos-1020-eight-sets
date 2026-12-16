import LopezBridge

/-! Translate both the sharp value and the equality condition from
predicate families to Finset families in the notation of the two inputs. -/
namespace EMC.U.Projection.Concrete.FromFinset
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n : Nat}

theorem binom_eq (n k : Nat) : binom n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [binom,Nat.choose_succ_succ,ih,ih,Nat.add_comm]

def target (n : Nat) : Nat :=
  if n ≤ 31 then n.choose 8 else if n = 32 then Nat.choose 31 8 else n.choose 8 - (n-3).choose 8
theorem value_eq (n : Nat) : General.value n = target n := by
  simp only [General.value,General.B,binom_eq,target]

def system (F : Finset (Finset (Fin n))) : Sets.System n := fun a => group a ∈ F
variable {F : Finset (Finset (Fin n))}
theorem uniform (h : ∀ a ∈ F, a.card = 8) : Sets.Uniform (system F) :=
  fun a ha => (count_group a).symm.trans (h _ ha)

def four {α : Type} (a b c d : α) (i : Fin 4) :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

theorem no_four (h : overlaps F) : Sets.NoMatching (system F) := by
  intro a b c d ha hb hc hd ab ac ad bc bd cd
  let v := four a b c d
  have all (i : Fin 4) : group (v i) ∈ F := by
    unfold v four
    split
    · exact ha
    split
    · exact hb
    split
    · exact hc
    · exact hd
  obtain ⟨i,j,ne,p,u,w⟩ := h (fun i => group (v i)) all
  have left := point.mp u
  have right := point.mp w
  have cases4 (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases cases4 i with rfl|rfl|rfl|rfl <;> rcases cases4 j with rfl|rfl|rfl|rfl
  all_goals first | exact ne rfl | exact ab p left right | exact ab p right left |
    exact ac p left right | exact ac p right left | exact ad p left right | exact ad p right left |
    exact bc p left right | exact bc p right left | exact bd p left right | exact bd p right left |
    exact cd p left right | exact cd p right left

theorem roundtrip (h : ∀ a ∈ F, a.card = 8) : groups (Sets.members (system F)) = F := by
  apply Finset.ext
  intro a
  rw [member,Sets.members_spec (uniform h),system,forth]

theorem number (h : ∀ a ∈ F, a.card = 8) : Sets.cardinal (system F) = F.card :=
  (cardinal (Sets.members_nodup _)).symm.trans (congrArg Finset.card (roundtrip h))

theorem optimum (exact8 : Sets.Classified n) :
    IsGreatest {m : Nat | ∃ G : Finset (Finset (Fin n)),
        (∀ a ∈ G, a.card = 8) ∧ overlaps G ∧ G.card = m} (target n) := by
  rw [← value_eq]
  constructor
  · obtain ⟨G,hu,hf,hc⟩ := exact8.1.2
    have e : (fun a => a ∈ Sets.members G) = G :=
      funext fun a => propext (Sets.members_spec hu a)
    have h : Sets.NoMatching (fun a => a ∈ Sets.members G) := e.symm ▸ hf
    exact ⟨groups (Sets.members G),sizes (fun a ha => hu a ((Sets.members_spec hu a).mp ha)),
       shared h,(cardinal (Sets.members_nodup _)).trans hc⟩
  · rintro m ⟨G,hu,hf,rfl⟩
    rw [← number hu]
    exact exact8.1.1 _ (uniform hu) (no_four hf)

theorem stars (exact8 : Sets.Classified n) (hn : 33 ≤ n)
    (hu : ∀ a ∈ F, a.card = 8) (hf : overlaps F) :
    F.card = n.choose 8 - (n-3).choose 8 ↔
      ∃ C : Finset (Fin n), C.card = 3 ∧ ∀ a : Finset (Fin n),
        a ∈ F ↔ a.card = 8 ∧ ∃ p ∈ a, p ∈ C := by
  have e := exact8.2 _ (uniform hu) (no_four hf)
  have h31 : ¬n ≤ 31 := by omega
  have h32 : n ≠ 32 := by omega
  rw [number hu,value_eq,target,ite_eq_right h31,ite_eq_right h32,
    Sets.Extremizers,ite_eq_right h31,dite_eq_right h32] at e
  rw [e]
  constructor
  · rintro ⟨T,sz,eq⟩
    refine ⟨group T,(count_group T).trans sz,?_⟩
    intro a
    have mem : a ∈ F ↔ system F (predicate a) := by rw [system,forth]
    rw [mem,eq,Sets.tripleStar,count_pred]
    simp only [point,predicate]
  · rintro ⟨C,sz,h⟩
    refine ⟨predicate C,(count_pred C).trans sz,?_⟩
    funext a
    apply propext
    simp only [system,h,count_group,point,Sets.tripleStar,predicate]
end
end EMC.U.Projection.Concrete.FromFinset
#print axioms EMC.U.Projection.Concrete.FromFinset.optimum
#print axioms EMC.U.Projection.Concrete.FromFinset.stars
