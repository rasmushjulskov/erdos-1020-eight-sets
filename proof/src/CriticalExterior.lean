import Critical

/-! Three-centre bound for any family, without a shifting or rank hypothesis.
Fix an edge avoiding the centres. Each of three disjoint draws outside the
edge and the centres receives a different centre. At least one completion
must be missing. Each draw is uniform and the three image lists are disjoint. -/
namespace EMC.General.Critical
open Sampling
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {n k : Nat} {F : Fam n} {T : Centres n} {pool : E n}

def exterior (r : Nat) (G : Fam n) (S : Centres n) :=
  (((edges n r).filter G).filter (avoids S)).length
def holes (r : Nat) (G : Fam n) (S : Centres n) :=
  ((edges n r).filter fun a => star S a && !(G a))

theorem account (r : Nat) (G : Fam n) (S : Centres n) (ht : weight S = 3) :
    size r G + (holes r G S).length = B n r + exterior r G S := by
  have p := complementary ((edges n r).filter G) (avoids S)
  have q := complementary ((edges n r).filter (star S)) G
  have h : ((edges n r).filter G).filter (fun a => !(avoids S a)) =
      ((edges n r).filter (star S)).filter G := by
    rw [List.filter_filter,List.filter_filter]
    simp only [star,Bool.and_comm]
  rw [h] at p
  have hs : ((edges n r).filter (star S)).length = B n r := star_size S ht r
  have eq : ((edges n r).filter (star S)).filter (fun a => !(G a)) = holes r G S := by
    rw [List.filter_filter]; simp only [holes,Bool.and_comm]
  rw [hs,eq] at q
  unfold size exterior
  omega

def attach (i : Fin n) (a : E n) := canon (i :: a)
theorem attached (i x : Fin n) (a : E n) : x ∈ attach i a ↔ x = i ∨ x ∈ a := by
  simp [attach,mem_canon]

theorem remove_centre (sp : pool.Sublist (ground n)) (av : avoids T pool = true)
    {i : Fin n} (ti : T i = true) {a : E n} (ha : a ∈ picks pool k) :
    (attach i a).filter (fun x => !(T x)) = a := by
  have sa := ((mem_picks _ _ _).mp ha).1
  unfold attach canon
  rw [List.filter_filter]
  apply image_eq (nd_ground _) (sa.trans sp)
  intro x _
  simp only [mask,Bool.and_eq_true,decide_eq_true_eq,List.mem_cons]
  constructor
  · intro h
    rcases h with ⟨neg,rfl|xa⟩
    · simp [ti] at neg
    · exact xa
  · intro xa
    exact ⟨List.all_eq_true.mp av _ (sa.subset xa),Or.inr xa⟩

theorem attach_legal (sp : pool.Sublist (ground n)) (av : avoids T pool = true)
    {i : Fin n} (ti : T i = true) {a : E n} (ha : a ∈ picks pool k) :
    attach i a ∈ edges n (k+1) := by
  obtain ⟨sa,la⟩ := (mem_picks _ _ _).mp ha
  have nd := (nd_ground _).sublist (sa.trans sp)
  have no : i ∉ a := by
    intro hi
    have := List.all_eq_true.mp av _ (sa.subset hi)
    simp [ti] at this
  exact canon_edge (List.nodup_cons.mpr ⟨no,nd⟩) (by simp [la])

theorem attach_apart (av : avoids T pool = true)
    {i j : Fin n} (ti : T i = true) (tj : T j = true) (ne : i ≠ j)
    {a b : E n} (ha : a ∈ picks pool k) (hb : b ∈ picks pool k) (ab : Apart a b) :
    Apart (attach i a) (attach j b) := by
  intro x hx hy
  rcases (attached _ _ _).mp hx with rfl|xa <;> rcases (attached _ _ _).mp hy with eq|xb
  · exact ne eq
  · have := List.all_eq_true.mp av _ (((mem_picks _ _ _).mp hb).1.subset xb)
    simp [ti] at this
  · subst x
    have := List.all_eq_true.mp av _ (((mem_picks _ _ _).mp ha).1.subset xa)
    simp [tj] at this
  · exact ab _ xa xb

def row (pool : E n) (k : Nat) (i : Fin n) := (picks pool k).map (attach i)

theorem row_nd (sp : pool.Sublist (ground n)) (av : avoids T pool = true)
    {i : Fin n} (ti : T i = true) : (row pool k i).Nodup := by
  rw [row,List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (picks_nodup ((nd_ground _).sublist sp) _)
  intro a b ha hb ne eq
  have h := congrArg (List.filter fun x => !(T x)) eq
  rw [remove_centre sp av ti ha,remove_centre sp av ti hb] at h
  exact ne h

theorem rows_apart (av : avoids T pool = true) {i j : Fin n}
    (ti : T i = true) (ne : i ≠ j) : ∀ a ∈ row pool k i, ∀ b ∈ row pool k j, a ≠ b := by
  intro a ha b hb eq
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
  have m : i ∈ attach j v := eq ▸ (attached i i u).mpr (Or.inl rfl)
  have vi := ((attached _ _ _).mp m).resolve_left ne
  have := List.all_eq_true.mp av _ (((mem_picks _ _ _).mp hv).1.subset vi)
  simp [ti] at this

theorem row_members (sp : pool.Sublist (ground n)) (av : avoids T pool = true)
    {i : Fin n} (ti : T i = true) : row pool k i ⊆ (edges n (k+1)).filter (star T) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact List.mem_filter.mpr ⟨attach_legal sp av ti hx,(hit _ _).mpr
    ⟨i,(attached _ _ _).mpr (Or.inl rfl),ti⟩⟩

theorem triple_loss (nf : Free (k+1) F) {e : E n} (yes : InFam (k+1) F e)
    (miss : avoids T e = true) (ht : weight T = 3)
    (sp : pool.Sublist (ground n)) (av : avoids T pool = true) (dis : Apart e pool)
    (pos : 0 < binom (pool.length-k) k) (pos' : 0 < binom (pool.length-k-k) k) :
    binom pool.length k ≤ (holes (k+1) F T).length := by
  have nd := (nd_ground n).sublist (show ((ground n).filter T).Sublist (ground n) from List.filter_sublist)
  unfold weight at ht
  generalize he : (ground n).filter T = s at ht nd
  rcases s with _|⟨i,_|⟨j,_|⟨l,t⟩⟩⟩ <;> simp at ht
  subst t
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have ctr : ∀ x ∈ [i,j,l], T x = true := by
    rw [← he]; exact fun x hx => (List.mem_filter.mp hx).2
  have ti := ctr i (by simp)
  have tj := ctr j (by simp)
  have tl := ctr l (by simp)
  let draws := row pool k i ++ row pool k j ++ row pool k l
  have distinct : draws.Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr
      ⟨row_nd sp av ti,row_nd sp av tj,rows_apart av ti nd.1.1⟩,row_nd sp av tl,?_⟩
    intro x hx
    rcases List.mem_append.mp hx with a|b
    · exact rows_apart av ti nd.1.2 x a
    · exact rows_apart av tj nd.2.1 x b
  have inside : draws ⊆ (edges n (k+1)).filter (star T) := List.append_subset.mpr
    ⟨List.append_subset.mpr ⟨row_members sp av ti,row_members sp av tj⟩,row_members sp av tl⟩
  have bound : (draws.filter (fun a => !(F a))).length ≤ (holes (k+1) F T).length := by
    apply (distinct.sublist List.filter_sublist).length_le_of_subset
    intro a ha
    obtain ⟨hs,hn⟩ := List.mem_filter.mp ha
    obtain ⟨hu,hy⟩ := List.mem_filter.mp (inside hs)
    exact List.mem_filter.mpr ⟨hu,by simp [hy,hn]⟩
  have sep {a : E n} {x : Fin n} (tx : T x = true) (ha : a ∈ picks pool k) :
      Apart e (attach x a) := by
    intro y ye ya
    rcases (attached _ _ _).mp ya with rfl|m
    · have := List.all_eq_true.mp miss _ ye
      simp [tx] at this
    · exact dis y ye (((mem_picks _ _ _).mp ha).1.subset m)
  apply Nat.le_trans _ bound
  let f := Draws.loss F
  have left : total draws f = (draws.filter (fun a => !(F a))).length := count _ _
  rw [← left]
  simp only [draws,row,Witness.total_append,Witness.total_map]
  have h := Draws.three_draws ((nd_ground _).sublist sp) k pos pos'
    (fun a => f (attach i a)) (fun b => f (attach j b)) (fun c => f (attach l c)) 1 (by
      intro a ha b hb c hc ab ac bc
      have bad : F (attach i a) = true → F (attach j b) = true → F (attach l c) = true → False :=
        fun x y z => nf _ _ _ _ yes ⟨attach_legal sp av ti ha,x⟩ ⟨attach_legal sp av tj hb,y⟩
          ⟨attach_legal sp av tl hc,z⟩ (sep ti ha) (sep tj hb) (sep tl hc)
          (attach_apart av ti tj nd.1.1 ha hb ab) (attach_apart av ti tl nd.1.2 ha hc ac)
          (attach_apart av tj tl nd.2.1 hb hc bc)
      cases x : F (attach i a) <;> cases y : F (attach j b) <;> cases z : F (attach l c) <;>
        simp [f,Draws.loss,x,y,z]
      exact bad x y z)
  rwa [picks_length,Nat.mul_one] at h

theorem exterior_loss (nf : Free (k+1) F) (ht : weight T = 3)
    {e : E n} (yes : InFam (k+1) F e) (miss : avoids T e = true)
    (pos : 0 < binom (n-3-(k+1)-k) k) (pos' : 0 < binom (n-3-(k+1)-k-k) k) :
    size (k+1) F + binom (n-3-(k+1)) k ≤ B n (k+1) + exterior (k+1) F T := by
  let xs := (ground n).filter fun x => !(T x)
  have cx := (complementary (ground n) T).trans (ground_len _)
  have nx : xs.length = n-3 := by unfold weight at ht; unfold xs; omega
  have se : e.Sublist xs := List.sublist_filter_iff.mpr ⟨e,sub yes.1,
    (List.filter_eq_self.mpr (List.all_eq_true.mp miss)).symm⟩
  let pool := Draws.rest xs e
  have sp : pool.Sublist (ground n) := List.Sublist.trans List.filter_sublist List.filter_sublist
  have pl : pool.length = n-3-(k+1) := by
    have h := Draws.rest_length ((nd_ground _).sublist List.filter_sublist) se
    rw [len yes.1,nx] at h
    exact Nat.eq_sub_of_add_eq' h
  have av : avoids T pool = true := by
    apply List.all_eq_true.mpr
    intro x hx
    have s : pool.Sublist xs := List.filter_sublist
    exact (List.mem_filter.mp (s.subset hx)).2
  have dis : Apart e pool := by
    intro x xe xp
    have := (List.mem_filter.mp xp).2
    simp [Draws.inside,xe] at this
  have h := triple_loss nf yes miss ht sp av dis (by rw [pl]; exact pos) (by rw [pl]; exact pos')
  rw [pl] at h
  exact Nat.le_trans (Nat.add_le_add_left h _) (Nat.le_of_eq (account _ _ _ ht))

end EMC.General.Critical
