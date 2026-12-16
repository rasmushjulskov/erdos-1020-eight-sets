import DeleteLink

/-! Reverse a compression at equality. A member missing the output
triple and a member missing its transposition would force a matching.
If they intersect, a fresh seven-set links the two choices. -/
namespace EMC.General
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {n : Nat} {i j : Fin n} {F : Fam n} {T : Centres n}

def Swapped (i j : Fin n) (T : Centres n) : Centres n := fun x => T (flip i j x)

theorem swap_weight (i j : Fin n) (T : Centres n) : weight (Swapped i j T) = weight T := by
  have h := acted_perm i j (nd_ground n)
  have hp : acted i j (ground n) = ground n := by
    apply List.filter_eq_self.mpr
    simp [ground]
  rw [hp] at h
  have hh := (h.symm.filter T).length_eq
  rw [List.filter_map,List.length_map] at hh
  exact hh

def Output (i j : Fin n) (F : Fam n) (T : Centres n) :=
  ∀ a ∈ edges n 8, compress i j F a = star T a

theorem pair_survives {a : E n} (ma : InFam 8 F a) (i j : Fin n) :
    compress i j F a = true ∨ compress i j F (acted i j a) = true := by
  by_cases u : up i j a
  · right
    simp [compress,(swap_flags i j a).1,u,action_invol i j ma.1,ma.2]
  · left
    simp [compress,u,ma.2]

theorem fixed_member (out : Output i j F T) {x : Fin n} (tx : T x = true)
    (xi : x ≠ i) (xj : x ≠ j) {a : E n} (ha : a ∈ edges n 8) (hx : x ∈ a) :
    InFam 8 F a := by
  have h : compress i j F a = true := (out _ ha).trans ((hit _ _).mpr ⟨x,hx,tx⟩)
  have hx' : x ∈ acted i j a := (mem_action _ _ _ _).mpr (by simp [flip,xi,xj,hx])
  have g : compress i j F (acted i j a) = true :=
    (out _ (action_edge _ _ ha)).trans ((hit _ _).mpr ⟨x,hx',tx⟩)
  refine ⟨ha,?_⟩
  by_cases d : down i j a
  · have u := (swap_flags i j a).2.mpr d
    have nd : ¬down i j (acted i j a) := fun h => u.2 h.1
    simp only [compress,nd,↓reduceIte,u,action_invol i j ha,Bool.and_eq_true] at g
    exact g.2
  · unfold compress at h
    simp only [d,↓reduceIte] at h
    split at h
    · exact (Bool.and_eq_true _ _ |>.mp h).1
    · exact h

theorem misses_output (out : Output i j F T) {a : E n} (ma : InFam 8 F a)
    (miss : star T a ≠ true) : up i j a ∧ T i = true ∧ T j = false := by
  have neg : compress i j F a ≠ true := by rw [out _ ma.1]; exact miss
  have u : up i j a := Classical.byContradiction fun h => neg (by simp [compress,h,ma.2])
  have tj : T j ≠ true := fun h => miss ((hit _ _).mpr ⟨j,u.1,h⟩)
  have h := (pair_survives ma i j).resolve_left neg
  rw [out _ (action_edge _ _ ma.1)] at h
  obtain ⟨x,hx,tx⟩ := (hit _ _).mp h
  have fx := (mem_action _ _ _ _).mp hx
  by_cases xi : x = i
  · subst x; exact ⟨u,tx,Bool.eq_false_iff.mpr tj⟩
  by_cases xj : x = j
  · subst x; contradiction
  exact False.elim (miss ((hit _ _).mpr ⟨x,by simpa [flip,xi,xj] using fx,tx⟩))

theorem misses_swap (out : Output i j F T) (tj : T j = false) {b : E n}
    (mb : InFam 8 F b) (miss : star (Swapped i j T) b ≠ true) : down i j b := by
  have neg : compress i j F (acted i j b) ≠ true := by
    rw [out _ (action_edge _ _ mb.1)]
    intro h
    obtain ⟨x,hx,tx⟩ := (hit _ _).mp h
    exact miss ((hit _ _).mpr ⟨flip i j x,(mem_action _ _ _ _).mp hx,by
      simp only [Swapped,invol,tx]⟩)
  have h := (pair_survives mb i j).resolve_right neg
  rw [out _ mb.1] at h
  obtain ⟨x,hx,tx⟩ := (hit _ _).mp h
  have xi : x = i := by
    by_cases xi : x = i
    · exact xi
    have xj : x ≠ j := fun e => by subst x; simp [tj] at tx
    exact False.elim (miss ((hit _ _).mpr ⟨x,hx,by simp [Swapped,flip,xi,xj,tx]⟩))
  subst x
  exact ⟨hx,fun hj => miss ((hit _ _).mpr ⟨j,hj,by simp [Swapped,flip_j,tx]⟩)⟩

def Fixed (i j : Fin n) (T : Centres n) (x : Fin n) :=
  T x = true ∧ x ≠ i ∧ x ≠ j

theorem fixed_two (ht : weight T = 3) (ti : T i = true) (tj : T j = false) :
    ∃ u v, Fixed i j T u ∧ Fixed i j T v ∧ u ≠ v := by
  let L := (ground n).filter T
  have nd : L.Nodup := (nd_ground n).sublist List.filter_sublist
  have hi : i ∈ L := List.mem_filter.mpr ⟨mem_ground _,ti⟩
  have perm := List.perm_cons_erase hi
  have good : ∀ x ∈ L.erase i, Fixed i j T x := by
    intro x hx
    obtain ⟨ne,m⟩ := nd.mem_erase_iff.mp hx
    have tx := (List.mem_filter.mp m).2
    exact ⟨tx,ne,fun e => by subst x; simp [tj] at tx⟩
  have hnd := List.Nodup.erase i nd
  have hl := perm.length_eq
  change L.length = 3 at ht
  rw [ht,List.length_cons] at hl
  generalize L.erase i = xs at hl hnd good
  rcases xs with _|⟨u,_|⟨v,t⟩⟩ <;> simp at hl
  exact ⟨u,v,good _ (by simp),good _ (by simp),
    fun e => (List.nodup_cons.mp hnd).1 (by simp [e])⟩

theorem through (out : Output i j F T) {u : Fin n} (hu : Fixed i j T u) (exclude : E n)
    (lo : u ∉ exclude) (room : exclude.length + 8 ≤ n) :
    ∃ c, InFam 8 F c ∧ Apart c exclude := by
  obtain ⟨xs,nd,l,sep⟩ := fresh (u :: exclude) 7 (by simp only [List.length_cons]; omega)
  have nu : u ∉ xs := fun h => sep _ h (by simp)
  have hc : canon (u::xs) ∈ edges n 8 :=
    canon_edge (List.nodup_cons.mpr ⟨nu,nd⟩) (by simp [l])
  refine ⟨_,fixed_member out hu.1 hu.2.1 hu.2.2 hc ((mem_canon _ _).mpr (by simp)),?_⟩
  intro x hx
  rcases List.mem_cons.mp ((mem_canon _ _).mp hx) with rfl|h
  · exact lo
  · exact fun m => sep _ h (List.mem_cons_of_mem u m)

theorem forbid_two (room : 32 ≤ n) (nf : Free 8 F) (out : Output i j F T)
    {u v : Fin n} (hu : Fixed i j T u) (hv : Fixed i j T v) (uv : u ≠ v)
    {a b : E n} (ma : InFam 8 F a) (mb : InFam 8 F b)
    (ua : u ∉ a) (ub : u ∉ b) (va : v ∉ a) (vb : v ∉ b) (ab : Apart a b) : False := by
  obtain ⟨c,mc,sc⟩ := through out hu (v :: (a ++ b)) (by simp [uv,ua,ub])
    (by simp only [List.length_cons,List.length_append,len ma.1,len mb.1]; omega)
  have vc : v ∉ c := fun h => sc _ h (by simp)
  obtain ⟨d,md,sd⟩ := through out hv (a ++ b ++ c) (by simp [va,vb,vc])
    (by simp only [List.length_append,len ma.1,len mb.1,len mc.1]; omega)
  exact nf a b c d ma mb mc md ab
    (fun x ha hc => sc _ hc (by simp [ha])) (fun x ha hd => sd _ hd (by simp [ha]))
    (fun x hb hc => sc _ hc (by simp [hb])) (fun x hb hd => sd _ hd (by simp [hb]))
    (fun x hc hd => sd _ hd (by simp [hc]))

theorem no_mixed (room : 32 ≤ n) (nf : Free 8 F) (out : Output i j F T)
    (ht : weight T = 3) {a b : E n} (ma : InFam 8 F a) (mb : InFam 8 F b)
    (miss : star T a ≠ true) (other : star (Swapped i j T) b ≠ true) : False := by
  obtain ⟨ua,ti,tj⟩ := misses_output out ma miss
  have db := misses_swap out tj mb other
  obtain ⟨u,v,hu,hv,uv⟩ := fixed_two ht ti tj
  have avoidA {x} (hx : Fixed i j T x) : x ∉ a :=
    fun m => miss ((hit _ _).mpr ⟨x,m,hx.1⟩)
  have avoidB {x} (hx : Fixed i j T x) : x ∉ b :=
    fun m => other ((hit _ _).mpr ⟨x,m,by simp [Swapped,flip,hx.2.1,hx.2.2,hx.1]⟩)
  obtain ⟨xs,nd,l,sep⟩ := fresh (i::j::u::v::(a ++ b)) 7 (by
    simp only [List.length_cons,List.length_append,len ma.1,len mb.1]; omega)
  have ni : i ∉ xs := fun h => sep _ h (by simp)
  have nj : j ∉ xs := fun h => sep _ h (by simp)
  have ne : i ≠ j := fun e => ua.2 (e ▸ ua.1)
  let c := canon (i::xs)
  have hc : c ∈ edges n 8 := canon_edge (List.nodup_cons.mpr ⟨ni,nd⟩) (by simp [l])
  have memc (z : Fin n) : z ∈ c ↔ z = i ∨ z ∈ xs := by rw [show c = _ from rfl,mem_canon,List.mem_cons]
  have mc : compress i j F c = true :=
    (out c hc).trans ((hit _ _).mpr ⟨i,(memc i).mpr (Or.inl rfl),ti⟩)
  have dc : down i j c := ⟨(memc i).mpr (Or.inl rfl),
    fun h => ((memc j).mp h).elim (Ne.symm ne) nj⟩
  have uc : u ∉ c := fun h => ((memc u).mp h).elim hu.2.1 (fun s => sep _ s (by simp))
  have vc : v ∉ c := fun h => ((memc v).mp h).elim hv.2.1 (fun s => sep _ s (by simp))
  simp only [compress,dc,↓reduceIte,Bool.or_eq_true] at mc
  rcases mc with fc|fc
  · apply forbid_two room nf out hu hv uv ma ⟨hc,fc⟩ (avoidA hu) uc (avoidA hv) vc
    intro x hx hy
    rcases (memc x).mp hy with rfl|h
    · exact ua.2 hx
    · exact sep x h (by simp [hx])
  · have u' : u ∉ acted i j c := by simp [mem_action,flip,hu.2.1,hu.2.2,uc]
    have v' : v ∉ acted i j c := by simp [mem_action,flip,hv.2.1,hv.2.2,vc]
    apply forbid_two room nf out hu hv uv mb ⟨action_edge i j hc,fc⟩ (avoidB hu) u' (avoidB hv) v'
    intro x hx hy
    have mem := (mem_action _ _ _ _).mp hy
    by_cases xi : x = i
    · subst x; rw [flip_i] at mem; exact dc.2 mem
    have xj : x ≠ j := fun e => db.2 (e ▸ hx)
    simp only [flip,xi,xj,↓reduceIte] at mem
    exact sep x (((memc x).mp mem).resolve_left xi) (by simp [hx])

theorem fill_cover {r : Nat} (sz : size r F = B n r) (ht : weight T = 3)
    (cov : ∀ a, InFam r F a → star T a = true) : Full r F := by
  refine ⟨T,ht,?_⟩
  exact (compare_filters _ F (star T) (fun a ha fa => cov a ⟨ha,fa⟩)).2.mp
    (sz.trans (star_size T ht r).symm)

theorem reverse_full (room : 32 ≤ n) (nf : Free 8 F) (h : Full 8 (compress i j F)) :
    Full 8 F := by
  have sz := (compress_size i j 8 F).symm.trans (full_size h)
  obtain ⟨T,ht,out⟩ := h
  by_cases cov : ∀ a, InFam 8 F a → star T a = true
  · exact fill_cover sz ht cov
  · apply fill_cover sz ((swap_weight i j T).trans ht)
    intro b mb
    apply Classical.byContradiction
    intro other
    apply cov
    intro a ma
    exact Classical.byContradiction fun miss => no_mixed room nf out ht ma mb miss other

theorem shift8 (room : 32 ≤ n) (nf : Free 8 F) :
    ∃ G : Fam n, Free 8 G ∧ size 8 G = size 8 F ∧ (Full 8 G → Full 8 F) ∧ Closed 8 G 0 := by
  let pred := fun G : Fam n => Free 8 G ∧ size 8 G = size 8 F ∧ (Full 8 G → Full 8 F)
  obtain ⟨G,⟨ng,eq,back⟩,cl⟩ := terminal (r:=8) (k:=0) pred (F:=F) ⟨nf,rfl,id⟩ (by
    rintro H ⟨nh,eh,rev⟩ i j _ _
    exact ⟨compress_free i j nh,(compress_size i j 8 H).trans eh,
      fun h => rev (reverse_full room nh h)⟩)
  exact ⟨G,ng,eq,back,cl⟩

end EMC.General
