import ShiftEMC

namespace EMC.General
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {n r : Nat}

def inc (a : E n) : E (n+1) := a.map Fin.castSucc
def top (a : E n) : E (n+1) := inc a ++ [Fin.last n]
def deletion (F : Fam (n+1)) : Fam n := fun a => F (inc a)
def link (F : Fam (n+1)) : Fam n := fun a => F (top a)

theorem picks_map {α β : Type} (f : α → β) (xs : List α) (k : Nat) :
    picks (xs.map f) k = (picks xs k).map (List.map f) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.map_cons,picks,ih,List.map_append,List.map_map]
      rfl

theorem shuffle {α : Type} (a b c d : List α) :
    (a ++ b ++ (c ++ d)).Perm (a ++ c ++ (b ++ d)) := by
  have h := (List.perm_append_comm (l₁:=b) (l₂:=c)).append_left a
  simpa only [List.append_assoc] using h.append_right d

theorem picks_snoc {α : Type} (xs : List α) (x : α) (r : Nat) :
    (picks (xs ++ [x]) (r+1)).Perm
      (picks xs (r+1) ++ (picks xs r).map (· ++ [x])) := by
  induction xs generalizing r with
  | nil => cases r <;> simp [picks]
  | cons y ys ih =>
    rw [List.cons_append,picks]
    cases r with
    | zero =>
      have h := (ih 0).append_right ((picks (ys ++ [x]) 0).map (y :: ·))
      simp only [picks_zero,List.map_cons,List.map_nil] at h
      rw [picks_zero]
      apply h.trans
      simp only [picks,picks_zero]
      simpa only [List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append]
        using (List.Perm.swap [y] [x] []).append_left (picks ys 1)
    | succ k =>
      apply ((ih _).append ((ih k).map (y :: ·))).trans
      simp only [picks,List.map_append]
      simp only [List.map_map,Function.comp_def,List.cons_append]
      exact shuffle _ _ _ _

theorem partition (n r : Nat) : (edges (n+1) (r+1)).Perm
    ((edges n (r+1)).map inc ++ (edges n r).map top) := by
  unfold edges ground
  rw [List.finRange_succ_last]
  apply (picks_snoc _ _ _).trans
  rw [picks_map,picks_map,List.map_map]
  exact List.Perm.refl _

theorem size_split (F : Fam (n+1)) (r : Nat) :
    size (r+1) F = size (r+1) (deletion F) + size r (link F) := by
  have h := ((partition n r).filter F).length_eq
  rw [List.filter_append,List.length_append,List.filter_map,List.filter_map,
    List.length_map,List.length_map] at h
  exact h

theorem inc_edge {a : E n} (ha : a ∈ edges n (r+1)) : inc a ∈ edges (n+1) (r+1) :=
  (partition n r).mem_iff.mpr (List.mem_append.mpr (Or.inl (List.mem_map_of_mem ha)))

theorem top_edge {a : E n} (ha : a ∈ edges n r) : top a ∈ edges (n+1) (r+1) :=
  (partition n r).mem_iff.mpr (List.mem_append.mpr (Or.inr (List.mem_map_of_mem ha)))

theorem inc_apart {a b : E n} (ab : Apart a b) : Apart (inc a) (inc b) := by
  intro x hx hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp hy
  exact ab _ hu ((Fin.castSucc_inj.mp eq) ▸ hv)

theorem deletion_free {F : Fam (n+1)} (nf : Free (r+1) F) : Free (r+1) (deletion F) := by
  intro a b c d ma mb mc md ab ac ad bc bd cd
  exact nf _ _ _ _ ⟨inc_edge ma.1,ma.2⟩ ⟨inc_edge mb.1,mb.2⟩
    ⟨inc_edge mc.1,mc.2⟩ ⟨inc_edge md.1,md.2⟩
    (inc_apart ab) (inc_apart ac) (inc_apart ad) (inc_apart bc) (inc_apart bd) (inc_apart cd)

def extend (a : E n) (x : Fin n) := acted x.castSucc (Fin.last n) (top a)

theorem mem_inc (a : E n) (x : Fin n) : x.castSucc ∈ inc a ↔ x ∈ a := by
  simp [inc,Fin.castSucc_inj]
theorem cast_ne_last (x : Fin n) : x.castSucc ≠ Fin.last n := by
  intro h; exact Nat.ne_of_lt x.isLt (congrArg Fin.val h)
theorem last_out (a : E n) : Fin.last n ∉ inc a := by
  simp [inc,cast_ne_last]
theorem extend_mem {a : E n} {x : Fin n} (out : x ∉ a) (z : Fin (n+1)) :
    z ∈ extend a x ↔ z = x.castSucc ∨ z ∈ inc a := by
  rw [extend,mem_action]
  by_cases h : z = x.castSucc
  · subst z; simp [flip_i,top]
  by_cases k : z = Fin.last n
  · subst z; simp [flip_j,top,mem_inc,out,last_out,cast_ne_last,h]
  simp [flip,h,k,top]

theorem extend_member {F : Fam (n+1)} (cl : Closed (r+1) F 0) {a : E n}
    (ma : InFam r (link F) a) {x : Fin n} (out : x ∉ a) :
    InFam (r+1) F (extend a x) := by
  refine ⟨action_edge _ _ (top_edge ma.1),
    cl x.castSucc (Fin.last n) (Nat.zero_le _) x.isLt _ ⟨top_edge ma.1,ma.2⟩ ?_⟩
  simp [up,top,mem_inc,out,cast_ne_last]

theorem extend_apart {a b : E n} {x y : Fin n} (ab : Apart a b)
    (xy : x ≠ y) (xa : x ∉ a) (xb : x ∉ b) (ya : y ∉ a) (yb : y ∉ b) :
    Apart (extend a x) (extend b y) := by
  intro z hz hw
  rcases (extend_mem xa z).mp hz with rfl|h
  · rcases (extend_mem yb _).mp hw with e|k
    · exact xy (Fin.castSucc_inj.mp e)
    · exact xb ((mem_inc _ _).mp k)
  · rcases (extend_mem yb z).mp hw with rfl|k
    · exact ya ((mem_inc _ _).mp h)
    · exact inc_apart ab _ h k

/-- Four disjoint members of the link extend by four distinct unused
labels. Only downward moves of the last point are needed. -/
theorem link_free {F : Fam (n+1)} (cl : Closed (r+1) F 0) (nf : Free (r+1) F)
    (room : 4*r+4 ≤ n) : Free r (link F) := by
  intro a b c d ma mb mc md ab ac ad bc bd cd
  obtain ⟨xs,nd,l,sep⟩ := fresh (a ++ b ++ c ++ d) 4 (by
    simp only [List.length_append,len ma.1,len mb.1,len mc.1,len md.1]; omega)
  rcases xs with _|⟨x,_|⟨y,_|⟨z,_|⟨w,tail⟩⟩⟩⟩ <;> simp at l
  subst tail
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have out (i : Fin n) (hi : i ∈ [x,y,z,w]) : i ∉ a ∧ i ∉ b ∧ i ∉ c ∧ i ∉ d := by
    have s := sep i hi
    simp only [List.mem_append,not_or] at s
    exact ⟨s.1.1.1,s.1.1.2,s.1.2,s.2⟩
  obtain ⟨xa,xb,xc,xd⟩ := out x (by simp)
  obtain ⟨ya,yb,yc,yd⟩ := out y (by simp)
  obtain ⟨za,zb,zc,zd⟩ := out z (by simp)
  obtain ⟨wa,wb,wc,wd⟩ := out w (by simp)
  exact nf _ _ _ _ (extend_member cl ma xa) (extend_member cl mb yb)
    (extend_member cl mc zc) (extend_member cl md wd)
    (extend_apart ab nd.1.1 xa xb ya yb) (extend_apart ac nd.1.2.1 xa xc za zc)
    (extend_apart ad nd.1.2.2 xa xd wa wd) (extend_apart bc nd.2.1.1 yb yc zb zc)
    (extend_apart bd nd.2.1.2 yb yd wb wd) (extend_apart cd nd.2.2.1 zc zd wc wd)

theorem upper_step (room : 4*r+4 ≤ n) (del : Upper n (r+1)) (lnk : Upper n r) :
    Upper (n+1) (r+1) := by
  intro F nf
  obtain ⟨G,ng,sz,cl⟩ := shift nf
  rw [← sz,size_split,B_pascal _ _ (by omega)]
  exact Nat.add_le_add (del _ (deletion_free ng)) (lnk _ (link_free cl ng room))

end EMC.General
