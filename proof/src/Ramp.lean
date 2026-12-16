import Bridge
import LinkFacts

/-! A linear deficit in shifted families follows by keeping a fixed
exterior in every deletion. The last-point link avoids three disjoint
edges outside that exterior. This condition survives deletion within
the link, so its original deficit at 33 also holds on larger grounds. -/
namespace EMC.General.Near
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {n : Nat}

theorem first_legal (h : 11 ≤ n) : firstExterior h ∈ edges n 8 := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  change firstExterior (n:=11+l) (Nat.le_add_right 11 l) ∈ edges (11+l) 8
  clear h
  induction l with
  | zero => rw [edges,mem_picks]; decide +kernel
  | succ l ih => exact inc_edge ih

def NoTriple (G : Fam n) (e : E n) :=
  ∀ a b c, InFam 7 G a → InFam 7 G b → InFam 7 G c →
    Apart a b → Apart a c → Apart b c →
    Apart a e → Apart b e → Apart c e → False

theorem noTriple_delete {G : Fam (n+1)} {e : E n} (nt : NoTriple G (inc e)) :
    NoTriple (deletion G) e := by
  intro a b c ma mb mc ab ac bc ae be ce
  exact nt _ _ _ ⟨inc_edge ma.1,ma.2⟩ ⟨inc_edge mb.1,mb.2⟩ ⟨inc_edge mc.1,mc.2⟩
    (inc_apart ab) (inc_apart ac) (inc_apart bc) (inc_apart ae) (inc_apart be) (inc_apart ce)

theorem noTriple_link (hn : 33 ≤ n) {F : Fam (n+1)} (cl : Closed 8 F 0)
    (nf : Free 8 F) {e : E n} (ve : e ∈ edges n 8) (ex : F (inc e) = true) :
    NoTriple (link F) e := by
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
  exact nf _ _ _ _ (extend_member cl ma xa) (extend_member cl mb yb)
    (extend_member cl mc zc) ⟨inc_edge ve,ex⟩
    (extend_apart ab nd.1.1 xa xb ya yb) (extend_apart ac nd.1.2 xa xc za zc)
    (extend_inc_apart ae xa xe) (extend_apart bc nd.2.1 yb yc zb zc)
    (extend_inc_apart be yb ye) (extend_inc_apart ce zc ze)


theorem six_from_33 : ∀ n, 33 ≤ n → Upper n 6 := by
  have r5 := propagate (m:=33) (r:=4) (by decide) (unshift_upper start5)
    (fun n _ => up_to_four n (by omega))
  exact propagate (m:=33) (r:=5) (by decide) (unshift_upper start6) r5

def SevenLoss (q : Nat) := ∀ G : Fam 33, Shifted 7 G → Free 7 G →
  Mixed.NoThree G → size 7 G + q ≤ B 33 7

theorem loss_all {q : Nat} (seven : SevenLoss q) (hn : 33 ≤ n) {G : Fam n}
    (sh : Shifted 7 G) (nf : Free 7 G) (nt : NoTriple G (firstExterior (by omega))) :
    size 7 G + q ≤ B n 7 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  change NoTriple G (firstExterior (n:=33+k) (Nat.le_trans (by decide : 11 ≤ 33)
    (Nat.le_add_right 33 k))) at nt
  clear hn
  induction k with
  | zero => exact seven _ sh nf nt
  | succ k ih =>
    have hd := ih (shifted_deletion sh) (deletion_free nf) (noTriple_delete (e:=firstExterior
      (n:=33+k) (by omega)) nt)
    have hl := six_from_33 (33+k) (by omega) _ (link_free (closed_of_shifted sh) nf (by omega))
    have s := size_split G 6
    have p := B_pascal (33+k) 6 (by omega)
    change size 7 G = size 7 (deletion G) + size 6 (link G) at s
    change B (33+(k+1)) 7 = B (33+k) 7 + B (33+k) 6 at p
    omega

def BaseLoss (m d : Nat) (hm : 33 ≤ m) := ∀ G : Fam m, Shifted 8 G → Free 8 G →
  G (firstExterior (by omega)) = true → size 8 G + d ≤ B m 8

theorem ramp {m d q : Nat} (hm : 33 ≤ m) (base : BaseLoss m d hm) (seven : SevenLoss q)
    (hn : m ≤ n) {F : Fam n} (sh : Shifted 8 F) (nf : Free 8 F)
    (ex : F (firstExterior (by omega)) = true) :
    size 8 F + (d + (n-m)*q) ≤ B n 8 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  change F (firstExterior (n:=m+k) (Nat.le_trans (by omega : 11 ≤ m) (Nat.le_add_right m k))) = true at ex
  rw [Nat.add_sub_cancel_left]
  clear hn
  induction k with
  | zero => simpa using base F sh nf ex
  | succ k ih =>
    have hd := ih (shifted_deletion sh) (deletion_free nf) ex
    have cl := closed_of_shifted sh
    have nt := noTriple_link (by omega : 33 ≤ m+k) cl nf (first_legal (by omega)) ex
    have hl := loss_all seven (by omega : 33 ≤ m+k) (shifted_link sh) (link_free cl nf (by omega)) nt
    have s := size_split F 7
    have p := B_pascal (m+k) 7 (by omega)
    change size 8 F = size 8 (deletion F) + size 7 (link F) at s
    change B (m+(k+1)) 8 = B (m+k) 8 + B (m+k) 7 at p
    rw [Nat.succ_mul]
    omega

theorem binom_pos (h : 7 ≤ n) : 0 < binom n 7 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    rw [← Nat.add_assoc,show binom (7+m+1) 7 = binom (7+m) 7 + binom (7+m) 6 from rfl]
    omega

theorem any_family {m d q : Nat} (hm : 33 ≤ m) (base : BaseLoss m d hm) (seven : SevenLoss q)
    (hn : m ≤ n) {F : Sets.System n} (hu : Sets.Uniform F) (nf : Sets.NoMatching F)
    (nc : ¬Sets.ThreeCover F) :
    Sets.cardinal F + min (binom (n-18) 7) (d + (n-m)*q) ≤ B n 8 := by
  apply Sets.transfer_deficit (k:=n-18) (by omega) (binom_pos (by omega)) (Nat.min_le_left _ _)
    _ hu nf nc
  intro G sh ng e me miss
  have ex := sh _ _ (first_legal (by omega)) me (first_earlier (by omega) me.1 miss)
  exact Nat.le_trans (Nat.add_le_add_left (Nat.min_le_right _ _) _) (ramp hm base seven hn sh ng ex)

end EMC.General.Near
#print axioms EMC.General.Near.any_family
