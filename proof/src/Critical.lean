import Assembly
import DeleteLink
import SmallEMC

/-! Reduction of the three rank inputs to two shifted exterior problems. -/
namespace EMC.General.Critical
open Sampling
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {n r : Nat} {F : Fam n}

def tri : Centres n := fun i => decide (i.val < 3)
def E6 : E 25 := [3,4,5,6,7,8]
def E7 : E 29 := [3,4,5,6,7,8,9]
def Z6 : E 25 := [17,18,19,20,21,22]
def Z7 : E 29 := [20,21,22,23,24,25,26]

theorem free_iff : Free r F ↔ U.Projection.FourFree r F :=
  ⟨fun h a ha b hb c hc d hd fa fb fc fd => h a b c d ⟨ha,fa⟩ ⟨hb,fb⟩ ⟨hc,fc⟩ ⟨hd,fd⟩,
   fun h a b c d ma mb mc md => h a ma.1 b mb.1 c mc.1 d md.1 ma.2 mb.2 mc.2 md.2⟩

theorem tri_cover (ht : weight (tri (n:=n)) = 3)
    (cov : ∀ a, InFam r F a → star tri a = true) : size r F ≤ B n r := by
  rw [← star_size tri ht]
  exact (compare_filters _ F _ (fun a ha fa => cov a ⟨ha,fa⟩)).1

theorem six_exterior {G : Fam 25} (sh : Shifted 6 G)
    (out : G E6 ≠ true) : size 6 G ≤ 102487 := by
  rw [show 102487 = B 25 6 by decide +kernel]
  apply tri_cover (by decide +kernel)
  intro x hx
  apply Classical.byContradiction
  intro miss
  apply out
  apply sh _ _ ((mem_picks _ _ _).mpr (by decide +kernel)) hx
  have l := len hx.1
  have so := sorted_edge hx.1
  rcases x with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,t⟩⟩⟩⟩⟩⟩ <;> simp at l
  subst t
  have lo : 3 ≤ a.val := Nat.le_of_not_gt fun h =>
    miss ((hit _ _).mpr ⟨a,by simp,decide_eq_true h⟩)
  simp only [sorted,List.pairwise_cons,List.forall_mem_cons] at so
  simp [E6,Earlier]
  omega

theorem seven_exterior {G : Fam 29} (sh : Shifted 7 G)
    (out : G E7 ≠ true) : size 7 G ≤ 902980 := by
  rw [show 902980 = B 29 7 by decide +kernel]
  apply tri_cover (by decide +kernel)
  intro x hx
  apply Classical.byContradiction
  intro miss
  apply out
  apply sh _ _ ((mem_picks _ _ _).mpr (by decide +kernel)) hx
  have l := len hx.1
  have so := sorted_edge hx.1
  rcases x with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,t⟩⟩⟩⟩⟩⟩⟩ <;> simp at l
  subst t
  have lo : 3 ≤ a.val := Nat.le_of_not_gt fun h =>
    miss ((hit _ _).mpr ⟨a,by simp,decide_eq_true h⟩)
  simp only [sorted,List.pairwise_cons,List.forall_mem_cons] at so
  simp [E7,Earlier]
  omega

theorem clique_of_E6 {G : Fam 25} (sh : Shifted 6 G) (yes : G E6 = true) :
    U.Projection.Clique G := by
  intro x hx small
  apply sh _ _ hx ⟨(mem_picks _ _ _).mpr (by decide +kernel),yes⟩
  have l := len (r:=6) (n:=25) hx
  have so := sorted_edge (r:=6) (n:=25) hx
  rcases x with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,t⟩⟩⟩⟩⟩⟩ <;> simp at l
  subst t
  have := small f (by simp)
  simp only [sorted,List.pairwise_cons,List.forall_mem_cons] at so
  simp [E6,Earlier]
  omega

theorem compress_clique {G : Fam 25} (c : U.Projection.Clique G)
    (i j : Fin 25) (lt : i.val < j.val) : U.Projection.Clique (compress i j G) := by
  intro a ha sm
  have fa := c a ha sm
  unfold compress
  split
  · simp [fa]
  split
  · rename_i h
    have lj := sm j h.1
    have sub : ∀ x ∈ acted i j a, x.val < 9 := by
      intro x hx
      have mem := (mem_action _ _ _ _).mp hx
      by_cases xi : x = i
      · subst x; omega
      by_cases xj : x = j
      · subst x; exact lj
      exact sm x (by simpa [flip,xi,xj] using mem)
    have fa' := c _ (action_edge (n:=25) (r:=6) _ _ ha) sub
    simp [fa,fa']
  · exact fa

theorem shift_clique {G : Fam 25} (nf : Free 6 G) (c : U.Projection.Clique G) :
    ∃ H, Free 6 H ∧ size 6 H = size 6 G ∧ Shifted 6 H ∧ H E6 = true := by
  let pred := fun H : Fam 25 => Free 6 H ∧ size 6 H = size 6 G ∧ U.Projection.Clique H
  obtain ⟨H,⟨nh,eq,k⟩,cl⟩ := terminal (r:=6) (k:=0) pred (F:=G) ⟨nf,rfl,c⟩ (by
    rintro J ⟨nj,ej,kj⟩ i j _ lt
    exact ⟨compress_free i j nj,(compress_size i j 6 J).trans ej,compress_clique kj i j lt⟩)
  exact ⟨H,nh,eq,stable cl,k E6 ((mem_picks _ _ _).mpr (by decide +kernel)) (by decide +kernel)⟩

theorem ordinary_of_restricted (h : U.Projection.RestrictedSix) : U.Projection.RankSix := by
  intro F nf
  obtain ⟨G,ng,eq,cl⟩ := shift (free_iff.mpr nf)
  change size 6 F ≤ 102487
  rw [← eq]
  by_cases yes : G E6 = true
  · exact Nat.le_trans (h G (free_iff.mp ng) (clique_of_E6 (stable cl) yes)) (by decide)
  · exact six_exterior (stable cl) yes

def Bound6 : Prop := ∀ G : Fam 25, Shifted 6 G → Free 6 G → G E6 = true → size 6 G ≤ 100947
def Bound7 : Prop := ∀ G : Fam 29, Shifted 7 G → Free 7 G → G E7 = true → size 7 G ≤ 902980

theorem six_iff : U.Projection.RestrictedSix ↔ Bound6 := by
  constructor
  · intro h G sh nf e
    exact h G (free_iff.mp nf) (clique_of_E6 sh e)
  intro h G nf c
  obtain ⟨H,nh,eq,sh,yes⟩ := shift_clique (free_iff.mpr nf) c
  change size 6 G ≤ 100947
  rw [← eq]
  exact h H sh nh yes

theorem seven_iff : Lopez29 ↔ Bound7 := by
  constructor
  · intro h G _ nf _
    exact h G (free_iff.mp nf)
  intro h F nf
  obtain ⟨G,ng,eq,cl⟩ := shift (r:=7) (n:=29) (F:=F) (free_iff.mpr nf)
  change size 7 F ≤ 902980
  rw [← eq]
  by_cases yes : G E7 = true
  · exact h G (stable cl) ng yes
  · exact seven_exterior (stable cl) yes

theorem ranks_iff : U.Assembly.Ranks ↔ Bound6 ∧ Bound7 := by
  constructor
  · exact fun a => ⟨six_iff.mp a.restricted,seven_iff.mp a.sevenBound⟩
  rintro ⟨six,seven⟩
  have h := six_iff.mpr six
  exact ⟨seven_iff.mpr seven,ordinary_of_restricted h,h⟩

end EMC.General.Critical
