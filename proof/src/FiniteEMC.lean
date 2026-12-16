import Erdos1020

/-! Canonical finite set families. At 33 and rank 8 these definitions
specialize to EMC's original family, membership, cardinal and NoFour. -/
namespace EMC.General
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev E (n : Nat) := List (Fin n)
abbrev Fam (n : Nat) := E n → Bool
abbrev Centres (n : Nat) := Fin n → Bool
def ground (n : Nat) := List.finRange n
def edges (n r : Nat) := picks (ground n) r
variable {n r : Nat}
def size (r : Nat) (F : Fam n) := ((edges n r).filter F).length
def InFam (r : Nat) (F : Fam n) (a : E n) := a ∈ edges n r ∧ F a = true
def Apart (a b : E n) := ∀ x ∈ a, x ∉ b
def Free (r : Nat) (F : Fam n) : Prop :=
  ∀ a b c d, InFam r F a → InFam r F b → InFam r F c → InFam r F d →
    Apart a b → Apart a c → Apart a d → Apart b c → Apart b d → Apart c d → False
def B (n r : Nat) := binom n r - binom (n-3) r
def Upper (n r : Nat) : Prop := ∀ F : Fam n, Free r F → size r F ≤ B n r
def star (T : Centres n) : Fam n := fun a => !(avoids T a)
def weight (T : Centres n) := ((ground n).filter T).length
def Full (r : Nat) (F : Fam n) : Prop :=
  ∃ T : Centres n, weight T = 3 ∧ ∀ a ∈ edges n r, F a = star T a
def Exact (n r : Nat) : Prop := ∀ F : Fam n, Free r F →
  size r F ≤ B n r ∧ (size r F = B n r ↔ Full r F)

theorem ground_len (n : Nat) : (ground n).length = n := by simp [ground]
theorem nd_ground (n : Nat) : (ground n).Nodup := List.nodup_finRange _
theorem mem_ground (x : Fin n) : x ∈ ground n := List.mem_finRange _
theorem nd_edges (n r : Nat) : (edges n r).Nodup := picks_nodup (nd_ground _) _
theorem edges_len (n r : Nat) : (edges n r).length = binom n r := by
  rw [edges,picks_length,ground_len]
theorem sub {a : E n} (ha : a ∈ edges n r) : a.Sublist (ground n) :=
  ((mem_picks _ _ _).mp ha).1
theorem len {a : E n} (ha : a ∈ edges n r) : a.length = r :=
  ((mem_picks _ _ _).mp ha).2
theorem edge_nd {a : E n} (ha : a ∈ edges n r) : a.Nodup :=
  (nd_ground n).sublist (sub ha)
theorem apart_symm {a b : E n} (h : Apart a b) : Apart b a := fun x hx hy => h x hy hx

theorem image_eq {xs e : E n} (nd : xs.Nodup) (he : e.Sublist xs)
    (p : Centres n) (hp : ∀ x ∈ xs, p x = true ↔ x ∈ e) : xs.filter p = e := by
  have sub' : e.Sublist (xs.filter p) := by
    exact List.sublist_filter_iff.mpr ⟨e,he,(List.filter_eq_self.mpr
      (fun x hx => (hp x (he.subset hx)).mpr hx)).symm⟩
  apply Eq.symm
  apply sub'.eq_of_length_le
  apply (List.Nodup.sublist List.filter_sublist nd).length_le_of_subset
  intro x hx
  obtain ⟨mem,h⟩ := List.mem_filter.mp hx
  exact (hp x mem).mp h

def mask (a : E n) : Centres n := fun x => decide (x ∈ a)
def canon (a : E n) := (ground n).filter (mask a)
theorem mem_canon (x : Fin n) (a : E n) : x ∈ canon a ↔ x ∈ a := by
  simp [canon,mask,mem_ground]
theorem canon_perm {a : E n} (nd : a.Nodup) : (canon a).Perm a := by
  exact (List.perm_ext_iff_of_nodup ((nd_ground n).sublist List.filter_sublist) nd).mpr
    (fun x => mem_canon x a)
theorem canon_edge {a : E n} (nd : a.Nodup) (hl : a.length = r) : canon a ∈ edges n r :=
  (mem_picks _ _ _).mpr ⟨List.filter_sublist,(canon_perm nd).length_eq.trans hl⟩
theorem mask_size {a : E n} (nd : a.Nodup) : weight (mask a) = a.length :=
  (canon_perm nd).length_eq
theorem fresh (exclude : E n) (k : Nat) (space : exclude.length + k ≤ n) :
    ∃ a : E n, a.Nodup ∧ a.length = k ∧ Apart a exclude := by
  let pool := (ground n).filter (fun x => !(mask exclude x))
  have small : (canon exclude).length ≤ exclude.length :=
    ((nd_ground n).sublist (show (canon exclude).Sublist (ground n) from List.filter_sublist)).length_le_of_subset
      (fun x hx => (mem_canon x _).mp hx)
  have hc : (canon exclude).length + pool.length = n :=
    (complementary _ _).trans (ground_len n)
  have enough : k ≤ pool.length := by omega
  refine ⟨pool.take k,((nd_ground n).sublist List.filter_sublist).sublist
    (List.take_sublist k pool),by simp [Nat.min_eq_left enough],?_⟩
  intro x hx
  have hx' := (List.mem_filter.mp ((List.take_sublist k pool).subset hx)).2
  simpa [mask] using hx'

theorem add_nd {a b : E n} (ha : a.Nodup) (hb : b.Nodup) (ab : Apart a b) :
    (a ++ b).Nodup :=
  List.nodup_append.mpr ⟨ha,hb,by intro x hx y hy e; subst y; exact ab x hx hy⟩

theorem four_room {a b c d : E n} (ha : a ∈ edges n r) (hb : b ∈ edges n r)
    (hc : c ∈ edges n r) (hd : d ∈ edges n r)
    (ab : Apart a b) (ac : Apart a c) (ad : Apart a d) (bc : Apart b c) (bd : Apart b d)
    (cd : Apart c d) : 4*r ≤ n := by
  have abc : (a ++ b ++ c).Nodup := add_nd (add_nd (edge_nd ha) (edge_nd hb) ab)
    (edge_nd hc) (by intro x hx; rcases List.mem_append.mp hx with h|h; exact ac x h; exact bc x h)
  have nd := add_nd abc (edge_nd hd) (by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (h|h)|h
    · exact ad x h
    · exact bd x h
    · exact cd x h)
  have h := nd.length_le_of_subset (show a ++ b ++ c ++ d ⊆ ground n from fun x _ => mem_ground x)
  simp only [List.length_append,ground_len,len ha,len hb,len hc,len hd] at h
  omega

theorem hit (T : Centres n) (a : E n) : star T a = true ↔ ∃ x ∈ a, T x = true := by
  simp [star,avoids]

theorem star_free (T : Centres n) (ht : weight T = 3) : Free r (star T) := by
  intro a b c d ma mb mc md ab ac ad bc bd cd
  obtain ⟨x,hx,tx⟩ := (hit _ _).mp ma.2
  obtain ⟨y,hy,ty⟩ := (hit _ _).mp mb.2
  obtain ⟨z,hz,tz⟩ := (hit _ _).mp mc.2
  obtain ⟨w,hw,tw⟩ := (hit _ _).mp md.2
  have nd : [x,y,z,w].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    have xy : x ≠ y := fun e => ab _ hx (e ▸ hy)
    have xz : x ≠ z := fun e => ac _ hx (e ▸ hz)
    have xw : x ≠ w := fun e => ad _ hx (e ▸ hw)
    have yz : y ≠ z := fun e => bc _ hy (e ▸ hz)
    have yw : y ≠ w := fun e => bd _ hy (e ▸ hw)
    have zw : z ≠ w := fun e => cd _ hz (e ▸ hw)
    simp [xy,xz,xw,yz,yw,zw]
  have sub' : [x,y,z,w] ⊆ (ground n).filter T := by
    intro i hi
    apply List.mem_filter.mpr
    refine ⟨mem_ground _,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption
  have h : 4 ≤ weight T := nd.length_le_of_subset sub'
  omega

theorem star_size (T : Centres n) (ht : weight T = 3) (r : Nat) :
    size r (star T) = B n r := by
  have hc := (complementary (ground n) T).trans (ground_len n)
  unfold weight at ht
  have len' : ((ground n).filter fun x => !(T x)).length = n - 3 := by omega
  have h : ((edges n r).filter (avoids T)).length + size r (star T) = binom n r :=
    (complementary _ _).trans (edges_len _ _)
  have eq : ((edges n r).filter (avoids T)).length = binom (n-3) r := by
    rw [edges,filter_picks,picks_length,len']
  exact Nat.eq_sub_of_add_eq' (eq ▸ h : binom (n-3) r + size r (star T) = binom n r)

theorem full_size {F : Fam n} (h : Full r F) : size r F = B n r := by
  obtain ⟨T,ht,eq⟩ := h
  exact ((compare_filters (edges n r) F (star T)
    (fun e he fe => (eq e he).symm.trans fe)).2.mpr eq).trans (star_size T ht r)

theorem B_pascal (n r : Nat) (hn : 3 ≤ n) : B (n+1) (r+1) = B n (r+1) + B n r := by
  obtain ⟨a,nd,l,_⟩ := fresh (n:=n) [] 3 (by simpa)
  have h := (mask_size nd).trans l
  have sub' (k : Nat) : binom (n-3) k ≤ binom n k := by
    have hc := (complementary (ground n) (mask a)).trans (ground_len n)
    unfold weight at h
    have hlen : ((ground n).filter fun x => !(mask a x)).length = n - 3 := by omega
    have le := List.length_filter_le (avoids (mask a)) (picks (ground n) k)
    rw [filter_picks,picks_length,picks_length,ground_len,hlen] at le
    exact le
  have h1 := sub' r
  have h2 := sub' (r+1)
  unfold B
  rw [show n+1-3 = n-3+1 by omega,binom,binom]
  omega

end EMC.General
