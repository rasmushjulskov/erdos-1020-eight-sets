import FiniteEMC

/-! Generalized versions of the supplied Swap, Weight and Closed
arguments. Here the rank and the ground set size are independent. -/
namespace EMC.General
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {n r : Nat}

def Earlier : E n → E n → Prop
  | [], [] => True
  | x::xs, y::ys => x.val ≤ y.val ∧ Earlier xs ys
  | _, _ => False

def Shifted (r : Nat) (G : Fam n) : Prop :=
  ∀ a b, a ∈ (edges n r) → InFam r G b → Earlier a b → G a = true

def flip (i j x : Fin n) := if x=i then j else if x=j then i else x
def acted (i j : Fin n) (a : E n) := (ground n).filter fun x => decide (flip i j x ∈ a)

def down (i j : Fin n) (a : E n) := i ∈ a ∧ j ∉ a
def up (i j : Fin n) (a : E n) := j ∈ a ∧ i ∉ a
instance (i j : Fin n) (a : E n) : Decidable (down i j a) := by unfold down; infer_instance
instance (i j : Fin n) (a : E n) : Decidable (up i j a) := by unfold up; infer_instance

def compress (i j : Fin n) (F : Fam n) : Fam n := fun a =>
  if down i j a then F a || F (acted i j a)
  else if up i j a then F a && F (acted i j a) else F a

theorem flip_i (i j : Fin n) : flip i j i = j := by simp [flip]
theorem flip_j (i j : Fin n) : flip i j j = i := by
  by_cases h : j=i <;> simp [flip,h]
theorem invol (i j x : Fin n) : flip i j (flip i j x) = x := by
  by_cases h : x=i
  · subst x; rw [flip_i,flip_j]
  by_cases k : x=j
  · subst x; rw [flip_j,flip_i]
  simp [flip,h,k]
theorem mem_action (i j x : Fin n) (a : E n) : x ∈ acted i j a ↔ flip i j x ∈ a := by
  simp [acted,ground]

theorem acted_perm (i j : Fin n) {a : E n} (nd : a.Nodup) :
    (acted i j a).Perm (a.map (flip i j)) := by
  apply (List.perm_ext_iff_of_nodup ((nd_ground n).sublist List.filter_sublist)
    (List.Pairwise.map (flip i j) (fun u v h eq => h (by
      have hh := congrArg (flip i j) eq
      simpa only [invol] using hh)) nd)).mpr
  intro x
  change x ∈ acted i j a ↔ _
  rw [mem_action,List.mem_map]
  exact ⟨fun h => ⟨_,h,invol _ _ _⟩,by rintro ⟨u,hu,rfl⟩; rw [invol]; exact hu⟩

theorem action_edge (i j : Fin n) {a : E n} (ha : a ∈ (edges n r)) : acted i j a ∈ (edges n r) := by
  apply (mem_picks _ _ _).mpr
  exact ⟨List.filter_sublist,by rw [(acted_perm i j (edge_nd ha)).length_eq,
    List.length_map,len ha]⟩

theorem action_invol (i j : Fin n) {a : E n} (ha : a ∈ (edges n r)) :
    acted i j (acted i j a) = a := by
  apply image_eq (nd_ground n) (sub ha)
  intro x _
  rw [decide_eq_true_eq,mem_action,invol]

theorem action_sep (i j : Fin n) {a b : E n} (ab : Apart a b) :
    Apart (acted i j a) (acted i j b) :=
  fun _ hx hy => ab _ ((mem_action _ _ _ _).mp hx) ((mem_action _ _ _ _).mp hy)

theorem action_fixed (i j : Fin n) {a : E n} (ha : a ∈ (edges n r)) (hi : i ∉ a) (hj : j ∉ a) :
    acted i j a = a := by
  apply image_eq (nd_ground n) (sub ha)
  intro x _
  rw [decide_eq_true_eq]
  unfold flip
  split
  · subst x; simp [hi,hj]
  split
  · subst x; simp [hi,hj]
  rfl

theorem action_perm (i j : Fin n) (r : Nat) : ((edges n r).map (acted i j)).Perm (edges n r) := by
  have hn : ((edges n r).map (acted i j)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (nd_edges n r)
    intro a b ha hb ne eq
    have he := congrArg (acted i j) eq
    rw [action_invol i j ha,action_invol i j hb] at he
    exact ne he
  apply (List.perm_ext_iff_of_nodup hn (nd_edges n r)).mpr
  intro a
  rw [List.mem_map]
  exact ⟨by rintro ⟨b,hb,rfl⟩; exact action_edge i j hb,
    fun h => ⟨_,action_edge i j h,action_invol i j h⟩⟩

theorem action_total (i j : Fin n) (r : Nat) (f : E n → Nat) :
    total (edges n r) (fun a => f (acted i j a)) = total (edges n r) f := by
  rw [← Witness.total_map,perm_total (action_perm i j r)]

theorem exists_new {i j : Fin n} {F : Fam n} {a : E n} (h : compress i j F a = true)
    (f : F a ≠ true) : down i j a ∧ F (acted i j a) = true := by
  unfold compress at h
  split at h
  · exact ⟨by assumption,by simpa [f] using h⟩
  · split at h <;> simp [f] at h

theorem unchanged {i j : Fin n} {F : Fam n} {a : E n} (ha : a ∈ (edges n r))
    (h : compress i j F a = true) (no : i ∉ a) : F (acted i j a) = true := by
  by_cases y : j ∈ a
  · simpa [compress,down,up,no,y] using ((show F a = true ∧ F (acted i j a) = true
      by simpa [compress,down,up,no,y] using h).2)
  rw [action_fixed i j ha no y]
  simpa [compress,down,up,no,y] using h

/-- If one edge was created, every other disjoint edge has an original
preimage under the same transposition. -/
theorem recover {i j : Fin n} {F : Fam n} {a b c d : E n} (nf : Free r F)
    (ma : InFam r (compress i j F) a) (mb : InFam r (compress i j F) b)
    (mc : InFam r (compress i j F) c) (md : InFam r (compress i j F) d)
    (ab : Apart a b) (ac : Apart a c) (ad : Apart a d)
    (bc : Apart b c) (bd : Apart b d) (cd : Apart c d) : F a = true := by
  apply Classical.byContradiction
  intro h
  obtain ⟨⟨ia,_⟩,fa⟩ := exists_new ma.2 h
  exact nf _ _ _ _ ⟨action_edge i j ma.1,fa⟩
    ⟨action_edge i j mb.1,unchanged mb.1 mb.2 (ab i ia)⟩
    ⟨action_edge i j mc.1,unchanged mc.1 mc.2 (ac i ia)⟩
    ⟨action_edge i j md.1,unchanged md.1 md.2 (ad i ia)⟩
    (action_sep _ _ ab) (action_sep _ _ ac) (action_sep _ _ ad)
    (action_sep _ _ bc) (action_sep _ _ bd) (action_sep _ _ cd)

theorem compress_free (i j : Fin n) {F : Fam n} (nf : Free r F) : Free r (compress i j F) := by
  intro a b c d ma mb mc md ab ac ad bc bd cd
  exact nf a b c d ⟨ma.1,recover nf ma mb mc md ab ac ad bc bd cd⟩
    ⟨mb.1,recover nf mb ma mc md (apart_symm ab) bc bd ac ad cd⟩
    ⟨mc.1,recover nf mc ma mb md (apart_symm ac) (apart_symm bc) cd ab ad bd⟩
    ⟨md.1,recover nf md ma mb mc (apart_symm ad) (apart_symm bd) (apart_symm cd) ab ac bc⟩
    ab ac ad bc bd cd

def mass (a : E n) := total a Fin.val
def score (F : Fam n) (w : E n → Nat) (a : E n) := if F a then w a else 0
def energy (r : Nat) (F : Fam n) := total (edges n r) (score F mass)

theorem flip_mass {i j : Fin n} {a : E n} (nd : a.Nodup) (ij : i.val < j.val)
    (h : up i j a) : mass (acted i j a) < mass a := by
  have p := List.perm_cons_erase h.1
  unfold mass
  rw [perm_total (acted_perm i j nd),perm_total (p.map (flip i j)),perm_total p,
    List.map_cons,total,total,flip_j,Witness.total_map]
  have eq : total (a.erase j) (fun x => (flip i j x).val) = total (a.erase j) Fin.val := by
    apply Sampling.congr
    intro x hx
    obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hx
    have xi : x ≠ i := fun e => h.2 (e ▸ mem)
    simp [flip,ne,xi]
  rw [eq]
  omega

def double (i j : Fin n) (F : Fam n) (w : E n → Nat) (a : E n) :=
  score F w a + score F w (acted i j a)

theorem doubled (i j : Fin n) (r : Nat) (F : Fam n) (w : E n → Nat) :
    total (edges n r) (double i j F w) = total (edges n r) (score F w) + total (edges n r) (score F w) := by
  unfold double
  rw [add,action_total]

theorem swap_flags (i j : Fin n) (a : E n) :
    (down i j (acted i j a) ↔ up i j a) ∧ (up i j (acted i j a) ↔ down i j a) := by
  simp [down,up,mem_action,flip_i,flip_j]

theorem double_le {i j : Fin n} {F : Fam n} {w : E n → Nat}
    (hw : ∀ a ∈ (edges n r), up i j a → w (acted i j a) ≤ w a)
    (a : E n) (ha : a ∈ (edges n r)) :
    double i j (compress i j F) w a ≤ double i j F w a := by
  have h1 := hw a ha
  have h2 := hw _ (action_edge i j ha)
  rw [action_invol i j ha,(swap_flags i j a).2] at h2
  have excl : ¬ (up i j a ∧ down i j a) := fun h => h.1.2 h.2.1
  simp only [double,score,compress,(swap_flags i j a).1,(swap_flags i j a).2,action_invol i j ha]
  by_cases d : down i j a <;> by_cases u : up i j a <;>
    by_cases ha' : F a = true <;> by_cases hb : F (acted i j a) = true <;> simp_all <;> omega

theorem score_le {i j : Fin n} {F : Fam n} {w : E n → Nat}
    (hw : ∀ a ∈ (edges n r), up i j a → w (acted i j a) ≤ w a) :
    total (edges n r) (score (compress i j F) w) ≤ total (edges n r) (score F w) := by
  have hh := mono (edges n r) (double_le (F:=F) hw)
  rw [doubled,doubled] at hh
  omega

theorem compress_size (i j : Fin n) (r : Nat) (F : Fam n) : size r (compress i j F) = size r F := by
  let w := fun _ : E n => (1 : Nat)
  have eq : total (edges n r) (double i j (compress i j F) w) = total (edges n r) (double i j F w) := by
    apply Sampling.congr
    intro a ha
    have excl : ¬ (up i j a ∧ down i j a) := fun h => h.1.2 h.2.1
    simp only [double,score,w,compress,(swap_flags i j a).1,(swap_flags i j a).2,action_invol i j ha]
    by_cases d : down i j a <;> by_cases u : up i j a <;>
      by_cases ha' : F a = true <;> by_cases hb : F (acted i j a) = true <;> simp_all
  rw [doubled,doubled] at eq
  have h : total (edges n r) (score (compress i j F) w) = total (edges n r) (score F w) := by omega
  unfold size
  rw [← count,← count]
  exact h

theorem strict {α : Type} (xs : List α) {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x)
    {a : α} (ha : a ∈ xs) (lt : f a < g a) : total xs f < total xs g := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [total,total]
    have rest := fun y hy => h y (List.mem_cons_of_mem x hy)
    rcases List.mem_cons.mp ha with rfl | m
    · exact Nat.add_lt_add_of_lt_of_le lt (mono xs rest)
    · exact Nat.add_lt_add_of_le_of_lt (h x (by simp)) (ih rest m)

theorem lighter {i j : Fin n} (ij : i.val < j.val) {F : Fam n} {a : E n} (ma : InFam r F a)
    (u : up i j a) (lack : F (acted i j a) ≠ true) :
    energy r (compress i j F) < energy r F := by
  have h : ∀ b ∈ (edges n r), up i j b → mass (acted i j b) ≤ mass b :=
    fun _ hb hb' => Nat.le_of_lt (flip_mass (edge_nd hb) ij hb')
  have d : ¬down i j a := fun hd => u.2 hd.1
  have lt : double i j (compress i j F) mass a < double i j F mass a := by
    simp [double,score,compress,d,u,(swap_flags i j a).1,
      ma.2,action_invol i j ma.1,lack]
    exact flip_mass (edge_nd ma.1) ij u
  have agg := strict (edges n r) (double_le h) ma.1 lt
  rw [doubled,doubled] at agg
  unfold energy
  omega

def Closed (r : Nat) (F : Fam n) (k : Nat) : Prop :=
  ∀ i j : Fin n, k ≤ i.val → i.val < j.val → ∀ a, InFam r F a → up i j a → F (acted i j a) = true

def sorted (a : E n) := a.Pairwise fun x y => x.val < y.val
theorem sorted_edge {a : E n} (ha : a ∈ (edges n r)) : sorted a :=
  List.Pairwise.sublist (sub ha)
    (show (ground n).Pairwise (fun x y => x.val < y.val) from List.pairwise_lt_finRange n)

theorem change_head {F : Fam n} {k : Nat} (cl : Closed r F k) (p a b : E n) (x y : Fin n)
    (lo : k ≤ x.val) (le : x.val ≤ y.val) (ha : (p ++ (x::a)) ∈ (edges n r))
    (hb : InFam r F (p ++ (y::b))) : InFam r F (p ++ (x::b)) := by
  by_cases eq : x=y
  · subst y; exact hb
  have lt : x.val < y.val := Nat.lt_of_le_of_ne le (fun h => eq (Fin.ext h))
  obtain ⟨sp,_,px⟩ := List.pairwise_append.mp (sorted_edge ha)
  obtain ⟨_,ys,py⟩ := List.pairwise_append.mp (sorted_edge hb.1)
  obtain ⟨yb,sb⟩ := List.pairwise_cons.mp ys
  have small : ∀ z ∈ p, z.val < x.val := fun z hz => px z hz x (by simp)
  have nox : x ∉ p ++ (y::b) := by
    intro h
    rcases List.mem_append.mp h with hp | h'
    · have := small x hp; omega
    · rcases List.mem_cons.mp h' with e | hx
      · exact eq e
      · have := yb x hx; omega
  have inc : up x y (p ++ (y::b)) := ⟨by simp,nox⟩
  have hnew : InFam r F (acted x y (p ++ (y::b))) :=
    ⟨action_edge x y hb.1,cl x y lo lt _ hb inc⟩
  have order : sorted (p ++ (x::b)) := by
    apply List.pairwise_append.mpr
    refine ⟨sp,List.pairwise_cons.mpr ⟨fun z hz => Nat.lt_trans lt (yb z hz),sb⟩,?_⟩
    intro z hz w hw
    rcases List.mem_cons.mp hw with rfl | m
    · exact small z hz
    · exact py z hz w (by simp [m])
  have fp : p.map (flip x y) = p := by
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    intro z hz
    have := small z hz
    have zx : z ≠ x := fun e => by subst z; omega
    have zy : z ≠ y := fun e => by subst z; omega
    simp [flip,zx,zy]
  have fb : b.map (flip x y) = b := by
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    intro z hz
    have := yb z hz
    have zx : z ≠ x := fun e => by subst z; omega
    have zy : z ≠ y := fun e => by subst z; omega
    simp [flip,zx,zy]
  have perm := acted_perm x y (edge_nd hb.1)
  rw [List.map_append,List.map_cons,flip_j,fp,fb] at perm
  have same := List.Perm.eq_of_pairwise (fun _ _ _ _ h g => False.elim (Nat.lt_asymm h g))
    (sorted_edge hnew.1) order perm
  rw [same] at hnew
  exact hnew

theorem earlier_closed {F : Fam n} {k : Nat} (cl : Closed r F k) (p a b : E n)
    (lo : ∀ i ∈ a, k ≤ i.val) (ha : p ++ a ∈ (edges n r))
    (hb : InFam r F (p ++ b)) (ear : Earlier a b) : F (p ++ a) = true := by
  induction a generalizing p b with
  | nil =>
    cases b with
    | nil => exact hb.2
    | cons => exact False.elim ear
  | cons x a ih =>
    cases b with
    | nil => exact False.elim ear
    | cons y b =>
      have h := change_head cl p a b x y (lo x (by simp)) ear.1 ha hb
      have hh := ih (p++[x]) b (fun i hi => lo i (by simp [hi]))
        (by simpa using ha) (by simpa using h) ear.2
      simpa using hh

theorem stable {F : Fam n} (cl : Closed r F 0) : Shifted r F :=
  fun a b ha hb e => earlier_closed cl [] a b (fun _ _ => Nat.zero_le _) ha hb e

theorem minimize {α : Type} (P : α → Prop) (w : α → Nat) (x : α) (h : P x) :
    ∃ y, P y ∧ ∀ z, P z → w y ≤ w z := by
  generalize hw : w x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases q : ∃ z, P z ∧ w z < n
    · obtain ⟨z,hz,lt⟩ := q
      exact ih _ lt z hz rfl
    · exact ⟨x,h,fun z hz => by
        have hn : ¬ w z < n := fun lt => q ⟨z,hz,lt⟩
        omega⟩

theorem terminal {k : Nat} {F : Fam n} (P : Fam n → Prop)
    (start : P F) (stay : ∀ G, P G → ∀ i j : Fin n, k ≤ i.val → i.val < j.val → P (compress i j G)) :
    ∃ G, P G ∧ Closed r G k := by
  obtain ⟨G,hg,min⟩ := minimize P (energy r) F start
  refine ⟨G,hg,?_⟩
  intro i j lo lt a ma upa
  apply Classical.byContradiction
  intro lack
  exact Nat.not_lt_of_le (min _ (stay G hg i j lo lt)) (lighter lt ma upa lack)


theorem shift {F : Fam n} (nf : Free r F) :
    ∃ G : Fam n, Free r G ∧ size r G = size r F ∧ Closed r G 0 := by
  let pred := fun G : Fam n => Free r G ∧ size r G = size r F
  obtain ⟨G,⟨ng,eq⟩,cl⟩ := terminal (r:=r) (k:=0) pred (F:=F) ⟨nf,rfl⟩ (by
    rintro H ⟨nh,eh⟩ i j _ _
    exact ⟨compress_free i j nh,(compress_size i j r H).trans eh⟩)
  exact ⟨G,ng,eq,cl⟩

end EMC.General
