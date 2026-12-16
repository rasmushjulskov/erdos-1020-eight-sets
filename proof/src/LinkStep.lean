import Eight1020

/-! A hereditary restriction on a shifted link. Three pairwise disjoint
members outside the fixed eight-set would lift to such a triple at
the preceding rank. Both branches of the deletion/link split therefore
retain the restriction. -/
namespace EMC.General.LinkStep
open Near
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
variable {n r d q : Nat}

def Avoid3 (r : Nat) (F : Fam n) (e : E n) :=
  ∀ a b c, InFam r F a → InFam r F b → InFam r F c →
    Apart a b → Apart a c → Apart b c →
    Apart a e → Apart b e → Apart c e → False

def Loss (r n d : Nat) := ∀ (hn : 11 ≤ n) (F : Fam n), Shifted r F → Free r F →
    Avoid3 r F (firstExterior hn) → size r F + d ≤ B n r

theorem weaken (h : Loss r n d) (hqd : q ≤ d) : Loss r n q := by
  intro hn F sh nf nt
  exact Nat.le_trans (Nat.add_le_add_left hqd _) (h hn F sh nf nt)

theorem zero (h : Upper n r) : Loss r n 0 := fun _ F _ nf _ => h F nf

theorem del {F : Fam (n+1)} {e : E n} (h : Avoid3 (r+1) F (inc e)) :
    Avoid3 (r+1) (deletion F) e := by
  intro a b c ma mb mc ab ac bc ae be ce
  exact h _ _ _ ⟨inc_edge ma.1,ma.2⟩ ⟨inc_edge mb.1,mb.2⟩ ⟨inc_edge mc.1,mc.2⟩
    (inc_apart ab) (inc_apart ac) (inc_apart bc) (inc_apart ae) (inc_apart be) (inc_apart ce)

theorem linked (room : 8 + 3*(r+1) ≤ n) {F : Fam (n+1)} (cl : Closed (r+1) F 0)
    {e : E n} (ve : e ∈ edges n 8) (nt : Avoid3 (r+1) F (inc e)) :
    Avoid3 r (link F) e := by
  intro a b c ma mb mc ab ac bc ae be ce
  obtain ⟨xs,nd,l,sep⟩ := fresh (a ++ b ++ c ++ e) 3 (by
    simp only [List.length_append,len ma.1,len mb.1,len mc.1,len ve]; omega)
  rcases xs with _|⟨x,_|⟨y,_|⟨z,tail⟩⟩⟩ <;> simp at l
  subst tail
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have out (i : Fin n) (hi : i ∈ [x,y,z]) : i ∉ a ∧ i ∉ b ∧ i ∉ c ∧ i ∉ e := by
    have s := sep i hi
    simp only [List.mem_append,not_or] at s
    exact ⟨s.1.1.1,s.1.1.2,s.1.2,s.2⟩
  obtain ⟨xa,xb,xc,xe⟩ := out x (by simp)
  obtain ⟨ya,yb,yc,ye⟩ := out y (by simp)
  obtain ⟨za,zb,zc,ze⟩ := out z (by simp)
  exact nt _ _ _ (extend_member cl ma xa) (extend_member cl mb yb) (extend_member cl mc zc)
    (extend_apart ab nd.1.1 xa xb ya yb) (extend_apart ac nd.1.2 xa xc za zc)
    (extend_apart bc nd.2.1 yb yc zb zc) (extend_inc_apart ae xa xe)
    (extend_inc_apart be yb ye) (extend_inc_apart ce zc ze)

theorem step (h3 : 8 + 3*(r+1) ≤ n) (h4 : 4*r+4 ≤ n)
    (hd : Loss (r+1) n d) (hl : Loss r n q) : Loss (r+1) (n+1) (d+q) := by
  intro _ F sh nf nt
  have hn : 11 ≤ n := by omega
  have cl := closed_of_shifted sh
  have a := hd hn _ (shifted_deletion sh) (deletion_free nf) (del (e:=firstExterior hn) nt)
  have b := hl hn _ (shifted_link sh) (link_free cl nf h4) (linked h3 cl (first_legal hn) nt)
  rw [size_split F r,B_pascal n r (by omega)]
  omega

theorem loss_one (n : Nat) : Loss 1 n 1 := by
  intro hn F sh _ nt
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let c : Fin n := ⟨2,by omega⟩
  have legal (i : Fin n) : [i] ∈ edges n 1 :=
    (mem_picks _ _ _).mpr ⟨List.singleton_sublist.mpr (mem_ground i),rfl⟩
  have few : (edges n 1).filter F ⊆ [[a],[b]] := by
    intro x hx
    obtain ⟨vx,fx⟩ := List.mem_filter.mp hx
    obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp (len vx)
    by_cases h : i.val < 2
    · have eq : i = a ∨ i = b := by
        have h' : i.val = 0 ∨ i.val = 1 := by omega
        exact h'.imp (fun e => Fin.ext e) (fun e => Fin.ext e)
      rcases eq with rfl|rfl <;> simp
    have present (u : Fin n) (hu : u.val ≤ i.val) : InFam 1 F [u] :=
      ⟨legal u,sh _ _ (legal u) ⟨vx,fx⟩ (by simp [Earlier,hu])⟩
    exfalso
    apply nt [a] [b] [c] (present a (by simp [a])) (present b (by simp [b]; omega))
      (present c (by simpa [c] using (Nat.le_of_not_gt h)))
    all_goals simp [Apart,a,b,c,firstExterior]
  have len2 := ((nd_edges n 1).sublist List.filter_sublist).length_le_of_subset few
  change size 1 F ≤ 2 at len2
  rw [B,binom_one,binom_one]
  omega

end EMC.General.LinkStep
#print axioms EMC.General.LinkStep.step
#print axioms EMC.General.LinkStep.loss_one
