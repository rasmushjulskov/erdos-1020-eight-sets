import CriticalExterior
import Strict

/-! Quantitative reverse shifting. With fewer than binom k 7 missing sets
in the output triple star, one can reverse containment, provided k points
fit outside the two edges and two fixed centres, and k ≥ 14. -/
namespace EMC.General.Near
open Sampling Critical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {n k : Nat} {i j : Fin n} {F H : Fam n} {T : Centres n}

def Within (F : Fam n) (T : Centres n) := ∀ a, InFam 8 F a → star T a = true
def HasCover (F : Fam n) := ∃ T, weight T = 3 ∧ Within F T

theorem misses_output (out : Within (compress i j F) T) {a : E n} (ma : InFam 8 F a)
    (miss : star T a ≠ true) : up i j a ∧ T i = true ∧ T j = false := by
  have neg : compress i j F a ≠ true := fun h => miss (out _ ⟨ma.1,h⟩)
  have u : up i j a := Classical.byContradiction fun h => neg (by simp [compress,h,ma.2])
  have tj : T j ≠ true := fun h => miss ((hit _ _).mpr ⟨j,u.1,h⟩)
  have h := (pair_survives ma i j).resolve_left neg
  obtain ⟨x,hx,tx⟩ := (hit _ _).mp (out _ ⟨action_edge i j ma.1,h⟩)
  have fx := (mem_action _ _ _ _).mp hx
  by_cases xi : x = i
  · subst x; exact ⟨u,tx,Bool.eq_false_iff.mpr tj⟩
  by_cases xj : x = j
  · subst x; contradiction
  exact False.elim (miss ((hit _ _).mpr ⟨x,by simpa [flip,xi,xj] using fx,tx⟩))

theorem misses_swap (out : Within (compress i j F) T) (tj : T j = false) {b : E n}
    (mb : InFam 8 F b) (miss : star (Swapped i j T) b ≠ true) : down i j b := by
  have neg : compress i j F (acted i j b) ≠ true := by
    intro h
    obtain ⟨x,hx,tx⟩ := (hit _ _).mp (out _ ⟨action_edge i j mb.1,h⟩)
    exact miss ((hit _ _).mpr ⟨flip i j x,(mem_action _ _ _ _).mp hx,by
      simp only [Swapped,invol,tx]⟩)
  have h := (pair_survives mb i j).resolve_right neg
  obtain ⟨x,hx,tx⟩ := (hit _ _).mp (out _ ⟨mb.1,h⟩)
  have xi : x = i := by
    by_cases xi : x = i
    · exact xi
    have xj : x ≠ j := fun e => by subst x; simp [tj] at tx
    exact False.elim (miss ((hit _ _).mpr ⟨x,hx,by simp [Swapped,flip,xi,xj,tx]⟩))
  subst x
  exact ⟨hx,fun hj => miss ((hit _ _).mpr ⟨j,hj,by simp [Swapped,flip_j,tx]⟩)⟩

theorem pool_of (room : 18 + k ≤ n) {a b : E n} (ma : InFam 8 F a) (mb : InFam 8 F b)
    (u v : Fin n) : ∃ p : E n, p.Sublist (ground n) ∧ p.length = k ∧ Apart p (u::v::(a++b)) := by
  obtain ⟨xs,nd,l,sep⟩ := fresh (u::v::(a++b)) k (by
    simp only [List.length_cons,List.length_append,len ma.1,len mb.1]; omega)
  exact ⟨canon xs,List.filter_sublist,(canon_perm nd).length_eq.trans l,
    fun x hx => sep _ ((mem_canon _ _).mp hx)⟩

theorem neighbor {p : E n} (sp : p.Sublist (ground n)) (ni : i ∉ p) (ti : T i = true)
    (few : (holes 8 H T).length < binom p.length 7) :
    ∃ x ∈ picks p 7, H (attach i x) = true := by
  have av : avoids (mask [i]) p = true := by
    apply List.all_eq_true.mpr
    intro y hy
    have ne : y ≠ i := fun e => ni (e ▸ hy)
    simp [mask,ne]
  have yes : mask [i] i = true := by simp [mask]
  apply Classical.byContradiction
  intro no
  have sub : row p 7 i ⊆ holes 8 H T := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have h : H (attach i x) ≠ true := fun eq => no ⟨x,hx,eq⟩
    have t : star T (attach i x) = true :=
      (hit _ _).mpr ⟨i,(attached _ _ _).mpr (Or.inl rfl),ti⟩
    exact List.mem_filter.mpr ⟨attach_legal sp av yes hx,by simp [t,h]⟩
  have le := (row_nd sp av yes).length_le_of_subset sub
  rw [row,List.length_map,picks_length] at le
  exact Nat.not_le_of_lt few le

theorem forbid_two (room : 18 + k ≤ n) (pos : 0 < binom (k-7) 7) (nf : Free 8 F)
    (few : (holes 8 (compress i j F) T).length < binom k 7)
    {u v : Fin n} (hu : Fixed i j T u) (hv : Fixed i j T v) (uv : u ≠ v)
    {a b : E n} (ma : InFam 8 F a) (mb : InFam 8 F b)
    (ua : u ∉ a) (ub : u ∉ b) (va : v ∉ a) (vb : v ∉ b)
    (hi : i ∈ a++b) (hj : j ∈ a++b) (ab : Apart a b) : False := by
  obtain ⟨p,sp,pl,sep⟩ := pool_of room ma mb u v
  have av : avoids (mask [u,v]) p = true := by
    apply List.all_eq_true.mpr
    intro y hy
    have h := sep _ hy
    simp only [List.mem_cons,not_or] at h
    simp [mask,h.1,h.2.1]
  have tu : mask [u,v] u = true := by simp [mask]
  have tv : mask [u,v] v = true := by simp [mask]
  let H := compress i j F
  let draws := row p 7 u ++ row p 7 v
  have distinct : draws.Nodup :=
    List.nodup_append.mpr ⟨row_nd sp av tu,row_nd sp av tv,rows_apart av tu uv⟩
  have inside : draws ⊆ (edges n 8).filter (star T) := by
    intro e he
    rcases List.mem_append.mp he with m|m
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact List.mem_filter.mpr ⟨attach_legal sp av tu hx,
        (hit _ _).mpr ⟨u,(attached _ _ _).mpr (Or.inl rfl),hu.1⟩⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
      exact List.mem_filter.mpr ⟨attach_legal sp av tv hx,
        (hit _ _).mpr ⟨v,(attached _ _ _).mpr (Or.inl rfl),hv.1⟩⟩
  have bound : (draws.filter (fun a => !(H a))).length ≤ (holes 8 H T).length := by
    apply (distinct.sublist List.filter_sublist).length_le_of_subset
    intro e he
    obtain ⟨hs,hn⟩ := List.mem_filter.mp he
    obtain ⟨he,hy⟩ := List.mem_filter.mp (inside hs)
    exact List.mem_filter.mpr ⟨he,by simp [hy,hn]⟩
  have free {x : E n} {w : Fin n} (wa : w ∉ a) (wb : w ∉ b) (hx : x ∈ picks p 7) :
      Apart (a++b) (attach w x) := by
    intro z hz h
    rcases (attached _ _ _).mp h with rfl|m
    · simp [wa,wb] at hz
    · exact sep _ (((mem_picks _ _ _).mp hx).1.subset m)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
  have stay {e} (d : Apart (a++b) e) (h : H e = true) : F e = true := by
    simpa [H,compress,up,down,d _ hi,d _ hj] using h
  have le : binom k 7 ≤ (draws.filter (fun a => !(H a))).length := by
    let f := Draws.loss H
    have left : total draws f = (draws.filter (fun a => !(H a))).length := count _ _
    rw [← left]
    simp only [draws,row,Witness.total_append,Witness.total_map]
    have h := Draws.two_draws ((nd_ground _).sublist sp) 7 (by rwa [pl])
      (fun x => f (attach u x)) (fun y => f (attach v y)) 0 1 (by
        intro x hx y hy xy
        have dx := free ua ub hx
        have dy := free va vb hy
        have bad : H (attach u x) = true → H (attach v y) = true → False :=
          fun l r => nf _ _ _ _ ma mb ⟨attach_legal sp av tu hx,stay dx l⟩
            ⟨attach_legal sp av tv hy,stay dy r⟩ ab
            (fun z hz => dx z (List.mem_append_left _ hz))
            (fun z hz => dy z (List.mem_append_left _ hz))
            (fun z hz => dx z (List.mem_append_right _ hz))
            (fun z hz => dy z (List.mem_append_right _ hz))
            (attach_apart av tu tv uv hx hy xy)
        cases xh : H (attach u x) <;> cases yh : H (attach v y) <;>
          simp [f,Draws.loss,xh,yh]
        exact bad xh yh)
    rwa [picks_length,pl,Nat.mul_one,Nat.mul_zero,Nat.zero_add] at h
  exact Nat.not_le_of_lt few (Nat.le_trans le bound)

theorem no_mixed (room : 18 + k ≤ n) (pos : 0 < binom (k-7) 7) (nf : Free 8 F)
    (out : Within (compress i j F) T) (few : (holes 8 (compress i j F) T).length < binom k 7)
    (ht : weight T = 3) {a b : E n} (ma : InFam 8 F a) (mb : InFam 8 F b)
    (miss : star T a ≠ true) (other : star (Swapped i j T) b ≠ true) : False := by
  obtain ⟨ua,ti,tj⟩ := misses_output out ma miss
  have db := misses_swap out tj mb other
  obtain ⟨u,v,hu,hv,uv⟩ := fixed_two ht ti tj
  have avoidA {x} (hx : Fixed i j T x) : x ∉ a :=
    fun m => miss ((hit _ _).mpr ⟨x,m,hx.1⟩)
  have avoidB {x} (hx : Fixed i j T x) : x ∉ b :=
    fun m => other ((hit _ _).mpr ⟨x,m,by simp [Swapped,flip,hx.2.1,hx.2.2,hx.1]⟩)
  obtain ⟨p,sp,pl,dis⟩ := pool_of room ma mb u v
  have ni : i ∉ p := fun h => dis _ h (by simp [db.1])
  obtain ⟨xs,hxs,mc⟩ := neighbor sp ni ti (H:=compress i j F) (by rwa [pl])
  have sep : Apart xs (u::v::(a++b)) := fun z hz => dis z (((mem_picks _ _ _).mp hxs).1.subset hz)
  have nj : j ∉ xs := fun h => sep _ h (by simp [ua.1])
  have ne : i ≠ j := fun e => ua.2 (e ▸ ua.1)
  let c := attach i xs
  have nd := (nd_ground _).sublist (((mem_picks _ _ _).mp hxs).1.trans sp)
  have ix : i ∉ xs := fun h => ni (((mem_picks _ _ _).mp hxs).1.subset h)
  have hc : c ∈ edges n 8 := canon_edge (List.nodup_cons.mpr ⟨ix,nd⟩)
    (by rw [List.length_cons,((mem_picks _ _ _).mp hxs).2])
  have memc (z : Fin n) : z ∈ c ↔ z = i ∨ z ∈ xs := attached _ _ _
  have dc : down i j c := ⟨(memc i).mpr (Or.inl rfl),
    fun h => ((memc j).mp h).elim (Ne.symm ne) nj⟩
  have uc : u ∉ c := fun h => ((memc u).mp h).elim hu.2.1 (fun s => sep _ s (by simp))
  have vc : v ∉ c := fun h => ((memc v).mp h).elim hv.2.1 (fun s => sep _ s (by simp))
  change compress i j F c = true at mc
  simp only [compress,dc,↓reduceIte,Bool.or_eq_true] at mc
  rcases mc with fc|fc
  · apply forbid_two room pos nf few hu hv uv ma ⟨hc,fc⟩ (avoidA hu) uc (avoidA hv) vc
      (List.mem_append_right _ dc.1) (List.mem_append_left _ ua.1)
    intro x hx hy
    rcases (memc x).mp hy with rfl|h
    · exact ua.2 hx
    · exact sep x h (by simp [hx])
  · have u' : u ∉ acted i j c := by simp [mem_action,flip,hu.2.1,hu.2.2,uc]
    have v' : v ∉ acted i j c := by simp [mem_action,flip,hv.2.1,hv.2.2,vc]
    have jc : j ∈ acted i j c := (mem_action _ _ _ _).mpr (by rw [flip_j]; exact dc.1)
    apply forbid_two room pos nf few hu hv uv mb ⟨action_edge i j hc,fc⟩ (avoidB hu) u' (avoidB hv) v'
      (List.mem_append_left _ db.1) (List.mem_append_right _ jc)
    intro x hx hy
    have mem := (mem_action _ _ _ _).mp hy
    by_cases xi : x = i
    · subst x; rw [flip_i] at mem; exact dc.2 mem
    have xj : x ≠ j := fun e => db.2 (e ▸ hx)
    simp only [flip,xi,xj,↓reduceIte] at mem
    exact sep x (((memc x).mp mem).resolve_left xi) (by simp [hx])

theorem reverse_cover (room : 18 + k ≤ n) (pos : 0 < binom (k-7) 7) (nf : Free 8 F)
    (big : B n 8 < size 8 F + binom k 7) (cov : HasCover (compress i j F)) :
    HasCover F := by
  obtain ⟨T,ht,out⟩ := cov
  have none : exterior 8 (compress i j F) T = 0 := by
    unfold exterior
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro a ha
      have h := out a (List.mem_filter.mp ha)
      simpa [star] using h
  have h := account 8 (compress i j F) T ht
  rw [none,compress_size] at h
  have few : (holes 8 (compress i j F) T).length < binom k 7 := by omega
  by_cases good : Within F T
  · exact ⟨T,ht,good⟩
  · refine ⟨_,(swap_weight i j T).trans ht,?_⟩
    intro b mb
    apply Classical.byContradiction
    intro other
    apply good
    intro a ma
    exact Classical.byContradiction fun miss => no_mixed room pos nf out few ht ma mb miss other

theorem weight3 (hn : 3 ≤ n) : weight (centres3 (n:=n)) = 3 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    unfold weight ground at *
    rw [← Nat.add_assoc,List.finRange_succ_last,List.filter_append,List.filter_map,List.length_append,
      List.length_map]
    have h : centres3 (Fin.last (3+m)) = false := by simp [centres3]
    rw [List.filter_cons,h]
    exact ih

theorem transfer_deficit {d : Nat} (room : 18 + k ≤ n) (pos : 0 < binom (k-7) 7)
    (cost : d ≤ binom k 7)
    (bound : ∀ G : Fam n, Shifted 8 G → Free 8 G →
      ∀ e, InFam 8 G e → star centres3 e ≠ true → size 8 G + d ≤ B n 8)
    (nf : Free 8 F) (nc : ¬ HasCover F) : size 8 F + d ≤ B n 8 := by
  apply Nat.le_of_not_gt
  intro big
  let pred := fun G : Fam n => Free 8 G ∧ size 8 G = size 8 F ∧ ¬ HasCover G
  obtain ⟨G,⟨ng,eq,non⟩,cl⟩ := terminal (r:=8) (k:=0) pred (F:=F) ⟨nf,rfl,nc⟩ (by
    rintro H ⟨nh,eh,rev⟩ i j _ _
    exact ⟨compress_free i j nh,(compress_size i j 8 H).trans eh,
      fun h => rev (reverse_cover room pos nh (by omega) h)⟩)
  apply non
  refine ⟨centres3,weight3 (by omega),?_⟩
  intro e me
  apply Classical.byContradiction
  intro miss
  have := bound G (stable cl) ng e me miss
  omega

end EMC.General.Near
#print axioms EMC.General.Near.transfer_deficit
