import SetFamilies

/-! Equality for the small sizes. Two disjoint absent edges would
give strict slack in the ordered partition average. Accordingly every
edge disjoint from an absent edge is present at equality. -/
namespace EMC.General.Draws
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n : Nat}

theorem strict_partition {r : Nat} {F : Fam n} (nf : Free r F)
    (pos' : 0 < binom (n-r-r) r)
    (pos'' : 0 < binom (n-r-r-r) r) {u v : E n}
    (hu : u ∈ edges n r) (hv : v ∈ edges n r) (uv : Apart u v)
    (mu : F u = false) (mv : F v = false) :
    binom n r < 4 * total (edges n r) (loss F) := by
  let d := binom (n-r) r
  let f := loss F
  have per : ∀ a ∈ edges n r, d ≤ d*f a + 3*total (picks (rest (ground n) a) r) f := by
    intro a ha
    cases ea : F a with
    | false =>
      have eq : f a = 1 := by simp [f,loss,ea]
      rw [eq,Nat.mul_one]
      omega
    | true =>
      have hl := rest_length (nd_ground n) (sub ha)
      rw [len ha,ground_len] at hl
      have eq : (rest (ground n) a).length = n-r := by omega
      have hd : (picks (rest (ground n) a) r).length = d := by rw [picks_length,eq]
      have h := three_draws (xs:=rest (ground n) a) ((nd_ground n).sublist List.filter_sublist)
        r (by rw [eq]; exact pos') (by rw [eq]; exact pos'') f f f 1 (by
          intro b hb c hc e he bc be ce
          obtain ⟨mb,ab⟩ := neighbour_mem.mp hb
          obtain ⟨mc,ac⟩ := neighbour_mem.mp hc
          obtain ⟨me,ae⟩ := neighbour_mem.mp he
          have no := nf a b c e ⟨ha,ea⟩
          cases eb : F b <;> cases ec : F c <;> cases ee : F e <;>
            simp [f,loss,eb,ec,ee]
          exact no ⟨mb,eb⟩ ⟨mc,ec⟩ ⟨me,ee⟩ ab ac ae bc be ce)
      rw [hd,Nat.mul_one] at h
      omega
  have nb : v ∈ picks (rest (ground n) u) r := neighbour_mem.mpr ⟨hv,uv⟩
  have fv : 0 < f v := by simp [f,loss,mv]
  have lt := General.strict _ (f:=fun _ => 0) (g:=f) (fun _ _ => Nat.zero_le _) nb fv
  rw [const,Nat.mul_zero] at lt
  have fu : f u = 1 := by simp [f,loss,mu]
  have agg := General.strict (edges n r) (f:=fun _ => d)
    (g:=fun a => d*f a + 3*total (picks (rest (ground n) a) r) f) per hu
    (by rw [fu,Nat.mul_one]; omega)
  rw [const,edges_len,add,mul,mul,edges,regular (nd_ground n),ground_len] at agg
  have le : binom n r * d < 4 * (d * total (picks (ground n) r) f) := by
    change binom n r * d < d * total (picks (ground n) r) f + 3 * (d * total (picks (ground n) r) f) at agg
    omega
  apply Classical.byContradiction
  intro bad
  have h := Nat.mul_le_mul_left d (Nat.le_of_not_gt bad)
  rw [Nat.mul_left_comm, Nat.mul_comm d (binom n r)] at h
  exact Nat.not_lt_of_ge h le

end EMC.General.Draws

namespace EMC.General.Boundary
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {F : Fam 32}

theorem intersect (nf : Free 8 F) (sz : size 8 F = binom 31 8)
    {u v : E 32} (hu : u ∈ edges 32 8) (hv : v ∈ edges 32 8)
    (uv : Apart u v) (mu : F u = false) : F v = true := by
  cases h : F v with
  | true => rfl
  | false =>
    have le := Draws.strict_partition nf (by decide +kernel)
      (by decide +kernel) hu hv uv mu h
    unfold Draws.loss at le
    rw [count] at le
    have hc : size 8 F + ((edges 32 8).filter fun a => !(F a)).length = binom 32 8 :=
      (complementary _ _).trans (edges_len _ _)
    have h32 : binom 32 8 = 10518300 := by decide +kernel
    have h31 : binom 31 8 = 7888725 := by decide +kernel
    omega

def bottom : E 32 := [0,1,2,3,4,5,6,7]

theorem bottom_edge : bottom ∈ edges 32 8 := by
  rw [edges,mem_picks]
  decide +kernel

theorem bottom_earlier {a : E 32} (ha : a ∈ edges 32 8) : Earlier bottom a := by
  have l := len ha
  have order := sorted_edge ha
  rcases a with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,_|⟨h,t⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at l
  subst t
  simp only [sorted,List.pairwise_cons,List.forall_mem_cons] at order
  simp [Earlier,bottom]
  omega

/-- At the boundary between the family and its complement an exchange
replaces a present edge b by a missing edge a, adding j. -/
theorem boundary (sz : size 8 F = binom 31 8) :
    ∃ (a b : E 32) (j : Fin 32), a ∈ edges 32 8 ∧ F a = false ∧
      InFam 8 F b ∧ j ∉ b ∧ (∀ x ∈ a, x = j ∨ x ∈ b) := by
  apply Classical.byContradiction
  intro no
  have same {i j : Fin 32} {a : E 32} (ha : a ∈ edges 32 8) (u : up i j a) :
      F (acted i j a) = F a := by
    have d := (swap_flags i j a).1.mpr u
    cases ea : F a <;> cases eb : F (acted i j a)
    · rfl
    · exfalso
      apply no
      refine ⟨a,acted i j a,j,ha,ea,⟨action_edge i j ha,eb⟩,d.2,?_⟩
      intro x hx
      by_cases xj : x = j
      · exact Or.inl xj
      have xi : x ≠ i := fun e => u.2 (e ▸ hx)
      exact Or.inr ((mem_action i j x a).mpr (by simp [flip,xi,xj,hx]))
    · exfalso
      apply no
      refine ⟨acted i j a,a,i,action_edge i j ha,eb,⟨ha,ea⟩,u.2,?_⟩
      intro x hx
      by_cases xi : x = i
      · exact Or.inl xi
      have xj : x ≠ j := fun e => d.2 (e ▸ hx)
      exact Or.inr (by simpa [mem_action,flip,xi,xj] using hx)
    · rfl
  have cl : Closed 8 F 0 := fun _ _ _ _ _ ma u => (same ma.1 u).trans ma.2
  have co : Closed 8 (fun a => !(F a)) 0 := by
    intro i j _ _ a ma u
    change (!(F (acted i j a))) = true
    rw [same ma.1 u]
    exact ma.2
  have const : ∀ a ∈ edges 32 8, F a = F bottom := by
    intro a ha
    cases h : F a with
    | true => exact (stable cl _ a bottom_edge ⟨ha,h⟩ (bottom_earlier ha)).symm
    | false =>
      have p := stable co _ a bottom_edge ⟨ha,by simp [h]⟩ (bottom_earlier ha)
      simpa using p.symm
  have h32 : binom 32 8 = 10518300 := by decide +kernel
  have h31 : binom 31 8 = 7888725 := by decide +kernel
  unfold size at sz
  cases hb : F bottom with
  | false =>
    have empty : (edges 32 8).filter F = [] := List.filter_eq_nil_iff.mpr (fun x hx => by rw [const x hx,hb]; decide)
    rw [empty,List.length_nil] at sz
    omega
  | true =>
    rw [List.filter_eq_self.mpr (fun x hx => (const x hx).trans hb),edges_len] at sz
    omega

theorem spare (exc : E 32) (h : exc.length + 8 ≤ 32) :
    ∃ e ∈ edges 32 8, Apart e exc := by
  obtain ⟨a,nd,l,sep⟩ := fresh exc 8 h
  exact ⟨_,canon_edge nd l,fun x hx => sep x ((mem_canon _ _).mp hx)⟩

theorem misses_j (nf : Free 8 F) (sz : size 8 F = binom 31 8)
    {a b z : E 32} {j : Fin 32} (ha : a ∈ edges 32 8) (ma : F a = false)
    (mb : InFam 8 F b) (ab : ∀ x ∈ a, x = j ∨ x ∈ b)
    (hz : z ∈ edges 32 8) (jz : j ∈ z) (zb : Apart z b) : F z = false := by
  obtain ⟨c,hc,sc⟩ := spare (z ++ b) (by rw [List.length_append,len hz,len mb.1]; decide)
  obtain ⟨d,hd,sd⟩ := spare (z ++ b ++ c) (by
    simp only [List.length_append,len hz,len mb.1,len hc]; decide)
  have ac : Apart a c := by
    intro x hx hy
    rcases ab x hx with rfl|e
    · exact sc _ hy (by simp [jz])
    · exact sc _ hy (by simp [e])
  have ad : Apart a d := by
    intro x hx hy
    rcases ab x hx with rfl|e
    · exact sd _ hy (by simp [jz])
    · exact sd _ hy (by simp [e])
  apply Bool.eq_false_iff.mpr
  intro fz
  exact nf z b c d ⟨hz,fz⟩ mb ⟨hc,intersect nf sz ha hc ac ma⟩
    ⟨hd,intersect nf sz ha hd ad ma⟩ zb
    (fun x hx hy => sc _ hy (by simp [hx])) (fun x hx hy => sd _ hy (by simp [hx]))
    (fun x hx hy => sc _ hy (by simp [hx])) (fun x hx hy => sd _ hy (by simp [hx]))
    (fun x hx hy => sd _ hy (by simp [hx]))

def avoiding (j : Fin 32) : Fam 32 := fun a => decide (j ∉ a)

theorem avoid_size (j : Fin 32) : size 8 (avoiding j) = binom 31 8 := by
  have h : avoiding j = avoids (mask [j]) := by
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [avoiding,decide_eq_true_eq,avoids,mask,List.all_eq_true,
      Bool.not_eq_true',decide_eq_false_iff_not,List.mem_singleton]
    exact ⟨fun h x hx e => h (e ▸ hx), fun h hx => h _ hx rfl⟩
  have hl := complementary (ground 32) (mask [j])
  have one : weight (mask [j]) = 1 := mask_size (by simp)
  unfold weight at one
  rw [ground_len,one] at hl
  have l : ((ground 32).filter fun x => !(mask [j] x)).length = 31 := by omega
  rw [h,size,edges,filter_picks,picks_length,l]

theorem rigidity (nf : Free 8 F) (sz : size 8 F = binom 31 8) :
    ∃ j, ∀ e ∈ edges 32 8, F e = avoiding j e := by
  obtain ⟨a,b,j,ha,ma,mb,jb,ab⟩ := boundary sz
  have sub : ∀ e ∈ edges 32 8, avoiding j e = true → F e = true := by
    intro e he miss
    have je : j ∉ e := of_decide_eq_true miss
    obtain ⟨xs,nd,l,sep⟩ := fresh (j::(b ++ e)) 7 (by
      simp only [List.length_cons,List.length_append,len mb.1,len he]; decide)
    have jx : j ∉ xs := fun h => sep _ h (by simp)
    let z := canon (j::xs)
    have hz : z ∈ edges 32 8 := canon_edge (List.nodup_cons.mpr ⟨jx,nd⟩) (by simp [l])
    have jz : j ∈ z := (mem_canon _ _).mpr (by simp)
    have zb : Apart z b := by
      intro x hx
      rcases List.mem_cons.mp ((mem_canon _ _).mp hx) with rfl|m
      · exact jb
      · exact fun h => sep _ m (by simp [h])
    have ze : Apart z e := by
      intro x hx
      rcases List.mem_cons.mp ((mem_canon _ _).mp hx) with rfl|m
      · exact je
      · exact fun h => sep _ m (by simp [h])
    exact intersect nf sz hz he ze (misses_j nf sz ha ma mb ab hz jz zb)
  have eq := (compare_filters (edges 32 8) (avoiding j) F sub).2.mp
    ((avoid_size j).trans sz.symm)
  exact ⟨j,fun e he => (eq e he).symm⟩

end EMC.General.Boundary

namespace EMC.Sets
open General
noncomputable section
open Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def avoidsPoint (j : Fin 32) : System 32 := fun A => count A = 8 ∧ ¬ A j

theorem equality32 (F : System 32) (hu : Uniform F) (nf : NoMatching F) :
    cardinal F = binom 31 8 ↔ ∃ j, F = avoidsPoint j := by
  rw [encoded_count]
  constructor
  · intro h
    obtain ⟨j,eq⟩ := General.Boundary.rigidity (encoded_free nf) h
    refine ⟨j,?_⟩
    funext A
    apply propext
    have hrel (h : count A = 8) : F A ↔ ¬A j := by
      have bit := Bool.eq_iff_iff.mp (eq _ (points_edge h))
      rw [encode,decide_eq_true_eq,to_set,General.Boundary.avoiding,decide_eq_true_eq,mem_points] at bit
      exact bit
    exact ⟨fun h => ⟨hu _ h, (hrel (hu _ h)).mp h⟩,fun h => (hrel h.1).mpr h.2⟩
  · rintro ⟨j,rfl⟩
    have eq : ∀ a ∈ edges 32 8, encode (avoidsPoint j) a = General.Boundary.avoiding j a := by
      intro a ha
      apply Bool.eq_iff_iff.mpr
      simp only [encode,avoidsPoint,decide_eq_true_eq,count_edge ha,true_and,
        General.Boundary.avoiding,asSet]
    exact ((compare_filters (edges 32 8) (encode (avoidsPoint j)) (General.Boundary.avoiding j)
      (fun a ha h => (eq a ha).symm.trans h)).2.mpr eq).trans (General.Boundary.avoid_size j)

def complete (n : Nat) : System n := fun A => count A = 8

theorem equality_complete {n : Nat} (F : System n) (hu : Uniform F) :
    cardinal F = binom n 8 ↔ F = complete n := by
  rw [encoded_count,size,← edges_len n 8]
  have iff : ((edges n 8).filter (encode F)).length = (edges n 8).length ↔
      ∀ a ∈ edges n 8, encode F a = true := by
    have h := (compare_filters (edges n 8) (encode F) (fun _ => true) (fun _ _ _ => rfl)).2
    rw [List.filter_eq_self.mpr (show ∀ x ∈ edges n 8, (fun _ => true) x = true from fun _ _ => rfl)] at h
    exact h
  rw [iff]
  constructor
  · intro all
    funext A
    apply propext
    refine ⟨hu A, fun h => ?_⟩
    have bit := all _ (points_edge h)
    rwa [encode,decide_eq_true_eq,to_set] at bit
  · rintro rfl a ha
    exact decide_eq_true (count_edge ha)

end
end EMC.Sets
