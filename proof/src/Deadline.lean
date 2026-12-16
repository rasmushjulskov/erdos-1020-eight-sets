import Erdos1020
/-! Scheduling four lists with repetitions. Sort occurrences by deadline
and assign successive points. Each resulting colour class is an earlier
canonical edge, and distinct colours are disjoint. -/
namespace EMC.U.Deadline
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
abbrev Item := Nat × Point

def earlier (x y : Item) := decide (x.2.val ≤ y.2.val)
def bucket (i : Nat) (xs : List Item) := (xs.filter fun x => x.1 == i).map Prod.snd
def due (t : Nat) (x : Item) := first t x.2
def cnt (t : Nat) (e : Edge) := (e.filter (first t)).length

theorem bucket_cons (i : Nat) (x : Item) (xs : List Item) :
    bucket i (x :: xs) =
      if x.1 == i then x.2 :: bucket i xs else bucket i xs := by
  simp only [bucket,List.filter_cons]
  split <;> rfl

theorem schedule (xs : List Item) (ps : Edge)
    (hx : xs.Pairwise (fun i j => earlier i j = true))
    (hp : ps.Pairwise (fun i j => i.val < j.val))
    (fit : ∀ t, (xs.filter (due t)).length ≤ cnt t ps) :
    ∃ ys : List Item, (ys.map Prod.snd).Sublist ps ∧
      ∀ i, Earlier (bucket i ys) (bucket i xs) := by
  induction xs generalizing ps with
  | nil => exact ⟨[],List.nil_sublist _,fun _ => trivial⟩
  | cons x xs ih =>
    obtain ⟨xmin,ordered⟩ := List.pairwise_cons.mp hx
    have haveSite := fit (x.2.val+1)
    have hhead : due (x.2.val+1) x = true := decide_eq_true (Nat.lt_succ_self _)
    simp only [List.filter_cons,hhead,↓reduceIte,List.length_cons,cnt] at haveSite
    cases ps with
    | nil => simp at haveSite
    | cons p ps =>
      obtain ⟨pmin,incr⟩ := List.pairwise_cons.mp hp
      have le : p.val ≤ x.2.val := by
        obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
          (Nat.lt_of_lt_of_le (Nat.succ_pos _) haveSite))
        obtain ⟨hq,sm⟩ := List.mem_filter.mp hq
        have hq' := of_decide_eq_true sm
        rcases List.mem_cons.mp hq with rfl | hm
        · omega
        · have := pmin q hm; omega
      have rem : ∀ t, (xs.filter (due t)).length ≤ cnt t ps := by
        intro t
        by_cases k : x.2.val < t
        · have good := fit t
          have dx : due t x = true := decide_eq_true k
          have dp : first t p = true := decide_eq_true (Nat.lt_of_le_of_lt le k)
          simp only [List.filter_cons,dx,↓reduceIte,List.length_cons,cnt,List.filter_cons,dp,
            ] at good
          exact Nat.le_of_succ_le_succ good
        · have zero : xs.filter (due t) = [] := by
            apply List.filter_eq_nil_iff.mpr
            intro y hy dy
            have xy : x.2.val ≤ y.2.val := of_decide_eq_true (xmin y hy)
            exact k (Nat.lt_of_le_of_lt xy (of_decide_eq_true dy))
          rw [zero]; exact Nat.zero_le _
      obtain ⟨ys,sub,ear⟩ := ih ps ordered incr rem
      refine ⟨(x.1,p)::ys,sub.cons_cons _,?_⟩
      intro i
      rw [bucket_cons,bucket_cons]
      by_cases xi : x.1 == i
      · simp only [xi,↓reduceIte,Earlier]; exact ⟨le,ear i⟩
      · simp only [xi]; exact ear i

theorem earlier_length {a b : Edge} (h : Earlier a b) : a.length = b.length := by
  induction a generalizing b with
  | nil => cases b <;> simp [Earlier] at h ⊢
  | cons p a ih =>
    cases b with
    | nil => exact False.elim h
    | cons q b => rw [List.length_cons,List.length_cons,ih h.2]

theorem apart {ys : List Item} (nd : (ys.map Prod.snd).Nodup) {i j : Nat} (ne : i ≠ j) :
    DisjointEdges (bucket i ys) (bucket j ys) := by
  have unique : ∀ u ∈ ys, ∀ v ∈ ys, u.2 = v.2 → u.1 = v.1 := by
    induction ys with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.nodup_cons] at nd
      intro u hu v hv eq
      rcases List.mem_cons.mp hu with rfl | a <;> rcases List.mem_cons.mp hv with rfl | b
      · rfl
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,b,eq.symm⟩))
      · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,a,eq⟩))
      · exact ih nd.2 u a v b eq
  intro x hx hy
  obtain ⟨u,h1,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,h2,e⟩ := List.mem_map.mp hy
  obtain ⟨hu,ei⟩ := List.mem_filter.mp h1
  obtain ⟨hv,ej⟩ := List.mem_filter.mp h2
  exact ne ((eq_of_beq ei).symm.trans ((unique _ hu _ hv e.symm).trans (eq_of_beq ej)))

def mark (i : Nat) (a : Edge) : List Item := a.map (i,·)
def occurrences (a b c d : Edge) := mark 0 a ++ mark 1 b ++ mark 2 c ++ mark 3 d
theorem bucket_mark (i j : Nat) (a : Edge) :
    bucket i (mark j a) = if j = i then a else [] := by
  induction a with
  | nil => simp [mark,bucket]
  | cons x a ih =>
    change bucket i ((j,x)::mark j a) = _
    rw [bucket_cons,ih]
    by_cases h : j=i <;> simp [h]

theorem bucket_append (i : Nat) (xs ys : List Item) :
    bucket i (xs ++ ys) = bucket i xs ++ bucket i ys := by
  simp [bucket]

theorem due_mark (t i : Nat) (a : Edge) :
    ((mark i a).filter (due t)).length = cnt t a := by
  simp [mark,List.filter_map,due,cnt,Function.comp_def]

def Fits (a b c d : Edge) : Prop :=
  ∀ t, cnt t a + cnt t b + cnt t c + cnt t d ≤ cnt t points

theorem no_four {F : Family} (shift : Shifted F) (nf : NoFour F)
    {a b c d : Edge} (ma : Member F a) (mb : Member F b) (mc : Member F c) (md : Member F d)
    (fit : Fits a b c d) : False := by
  let os := occurrences a b c d
  let xs := os.mergeSort earlier
  have perm : xs.Perm os := List.mergeSort_perm _ _
  have ordered : xs.Pairwise (fun x y => earlier x y = true) :=
    List.pairwise_mergeSort (le:=earlier)
      (by simp [earlier]; intro x y z; exact Nat.le_trans)
      (by simp [earlier]; intro x y; exact Nat.le_total _ _) _
  have cap : ∀ t, (xs.filter (due t)).length ≤ cnt t points := by
    intro t
    rw [(perm.filter (due t)).length_eq]
    simpa only [os,occurrences,List.filter_append,List.length_append,due_mark] using fit t
  obtain ⟨ys,sub,ear⟩ := schedule xs points ordered (by decide +kernel) cap
  have nd : (ys.map Prod.snd).Nodup :=
    List.Nodup.sublist sub (by decide +kernel : points.Nodup)
  have get : ∀ (i : Nat) (e : Edge), Member F e → bucket i os = e → Member F (bucket i ys) := by
    intro i e m eq
    have perm' : (bucket i xs).Perm e := by
      rw [← eq]
      exact (perm.filter _).map _
    have weak : (bucket i xs).Pairwise (fun x y => x.val ≤ y.val) :=
      (ordered.filter _).map Prod.snd (fun _ _ h => of_decide_eq_true h)
    have st : e.Pairwise (fun x y => x.val ≤ y.val) :=
      (Move.sorted_edge m.1).imp (fun h => Nat.le_of_lt h)
    have same := List.Perm.eq_of_pairwise (fun _ _ _ _ h g => Fin.ext (Nat.le_antisymm h g))
      weak st perm'
    have h := ear i
    rw [same] at h
    have valid : bucket i ys ∈ allEdges := (mem_picks _ _ _).mpr
      ⟨(List.filter_sublist.map Prod.snd).trans sub,(earlier_length h).trans (Witness.length_free m.1)⟩
    exact ⟨valid,shift _ _ valid m h⟩
  apply nf _ _ _ _
    (get 0 a ma (by simp [os,occurrences,bucket_append,bucket_mark]))
    (get 1 b mb (by simp [os,occurrences,bucket_append,bucket_mark]))
    (get 2 c mc (by simp [os,occurrences,bucket_append,bucket_mark]))
    (get 3 d md (by simp [os,occurrences,bucket_append,bucket_mark])) <;>
      exact apart nd (by decide +kernel)

end EMC.U.Deadline
#print axioms EMC.U.Deadline.no_four
#check EMC.U.Deadline.no_four
