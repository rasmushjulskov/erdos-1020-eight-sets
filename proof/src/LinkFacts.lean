import Mixed
import From33

namespace EMC.General
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n r : Nat}

def inPrefix (t : Nat) (x : Fin n) : Bool := decide (x.val ≤ t)

theorem later_tail {x : Fin n} {a : E n} (s : sorted (x::a)) {t : Nat} (lt : t < x.val) :
    a.filter (inPrefix t) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro z hz
  have h := (List.pairwise_cons.mp s).1 z hz
  simp [inPrefix,show ¬z.val ≤ t by omega]

theorem earlier_of_counts {a b : E n} (sa : sorted a) (sb : sorted b) (l : a.length = b.length)
    (cum : ∀ t, (b.filter (inPrefix t)).length ≤ (a.filter (inPrefix t)).length) : Earlier a b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [Earlier]
  | cons x a ih =>
    cases b with
    | nil => simp at l
    | cons y b =>
      have xy : x.val ≤ y.val := by
        apply Nat.le_of_not_gt
        intro bad
        have h := cum y.val
        have no : inPrefix y.val x = false := by simp [inPrefix, Nat.not_le_of_lt bad]
        have yes : inPrefix y.val y = true := by simp [inPrefix]
        simp [yes,no,later_tail sa bad] at h
      refine ⟨xy,ih (List.pairwise_cons.mp sa).2 (List.pairwise_cons.mp sb).2
        (Nat.succ.inj l) ?_⟩
      intro t
      by_cases k : y.val ≤ t
      · have h := cum t
        have hx : inPrefix t x = true := decide_eq_true (Nat.le_trans xy k)
        have hy : inPrefix t y = true := decide_eq_true k
        simpa [hx,hy] using h
      · rw [later_tail sb (Nat.lt_of_not_ge k)]
        exact Nat.zero_le _

theorem closed_of_shifted {F : Fam n} (sh : Shifted r F) : Closed r F 0 := by
  intro i j _ lt a ma up
  have ve := action_edge i j ma.1
  apply sh _ _ ve ma
  apply earlier_of_counts (sorted_edge ve) (sorted_edge ma.1) ((len ve).trans (len ma.1).symm)
  intro t
  rw [((acted_perm i j (edge_nd ma.1)).filter (inPrefix t)).length_eq,
    List.filter_map,List.length_map]
  apply (compare_filters _ _ _ ?_).1
  intro x hx p
  have xi : x ≠ i := fun e => up.2 (e ▸ hx)
  have le : x.val ≤ t := of_decide_eq_true p
  change inPrefix t (flip i j x) = true
  apply decide_eq_true
  unfold flip
  split
  · contradiction
  split
  · subst x; omega
  · exact le

theorem earlier_inc {a b : E n} (h : Earlier a b) : Earlier (inc a) (inc b) := by
  induction a generalizing b with
  | nil => cases b <;> exact h
  | cons x a ih =>
    cases b with
    | nil => exact h
    | cons y b => exact ⟨h.1,ih h.2⟩

theorem earlier_top {a b : E n} (h : Earlier a b) : Earlier (top a) (top b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨Nat.le_refl _,True.intro⟩
    | cons => exact False.elim h
  | cons x a ih =>
    cases b with
    | nil => exact False.elim h
    | cons y b => exact ⟨h.1,ih h.2⟩

theorem shifted_deletion {F : Fam (n+1)} (sh : Shifted (r+1) F) : Shifted (r+1) (deletion F) :=
  fun _ _ ha mb h => sh _ _ (inc_edge ha) ⟨inc_edge mb.1,mb.2⟩ (earlier_inc h)

theorem shifted_link {F : Fam (n+1)} (sh : Shifted (r+1) F) : Shifted r (link F) :=
  fun _ _ ha mb h => sh _ _ (top_edge ha) ⟨top_edge mb.1,mb.2⟩ (earlier_top h)

theorem extend_inc_apart {a b : E n} {x : Fin n}
    (ab : Apart a b) (xa : x ∉ a) (xb : x ∉ b) : Apart (extend a x) (inc b) := by
  intro z hz hw
  rcases (extend_mem xa z).mp hz with rfl|e
  · exact xb ((mem_inc _ _).mp hw)
  · exact inc_apart ab _ e hw

theorem link_no_three {F : Fam 34} (cl : Closed 8 F 0) (nf : Free 8 F)
    (ex : F (inc Leaves.E0) = true) : Mixed.NoThree (link F) := by
  intro a b c ma mb mc ab ac bc ae be ce
  have ve : Leaves.E0 ∈ edges 33 8 := by rw [edges,mem_picks]; decide +kernel
  obtain ⟨xs,nd,l,sep⟩ := fresh (a ++ b ++ c ++ Leaves.E0) 3 (by
    simp only [List.length_append,len ma.1,len mb.1,len mc.1,len ve]; decide)
  rcases xs with _|⟨x,_|⟨y,_|⟨z,tail⟩⟩⟩ <;> simp at l
  subst tail
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have out (i : Fin 33) (hi : i ∈ [x,y,z]) : i ∉ a ∧ i ∉ b ∧ i ∉ c ∧ i ∉ Leaves.E0 := by
    have s := sep i hi
    simp only [List.mem_append,not_or] at s
    exact ⟨s.1.1.1,s.1.1.2,s.1.2,s.2⟩
  obtain ⟨xa,xb,xc,xe⟩ := out x (by simp)
  obtain ⟨ya,yb,yc,ye⟩ := out y (by simp)
  obtain ⟨za,zb,zc,ze⟩ := out z (by simp)
  exact nf _ _ _ _ (extend_member cl ma xa) (extend_member cl mb yb)
    (extend_member cl mc zc) ⟨inc_edge ve,ex⟩
    (extend_apart ab nd.1.1 xa xb ya yb) (extend_apart ac nd.1.2 xa xc za zc)
    (extend_inc_apart ae xa xe) (extend_apart bc nd.2.1 yb yc zb zc)
    (extend_inc_apart be yb ye) (extend_inc_apart ce zc ze)

theorem to_original {F : Fam 33} (sh : Shifted 8 F) : EMC.Shifted F := by
  intro a b va mb ab
  apply sh _ _ va mb
  clear va mb
  induction a generalizing b with
  | nil => cases b <;> exact ab
  | cons x xs ih =>
    cases b with
    | nil => exact ab
    | cons y ys => exact ⟨ab.1,ih _ ab.2⟩

end EMC.General
