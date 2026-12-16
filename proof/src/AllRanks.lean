import SixLeaves
import SmallEMC
import LowerRanks
import ReverseShift

namespace EMC.General
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
variable {n : Nat}

def liftMask (T : Centres n) : Centres (n+1) :=
  Fin.lastCases (motive:=fun _ => Bool) false T

theorem lift_cast (T : Centres n) (x : Fin n) : liftMask T x.castSucc = T x :=
  Fin.lastCases_castSucc _
theorem lift_last (T : Centres n) : liftMask T (Fin.last n) = false :=
  Fin.lastCases_last

theorem lift_weight (T : Centres n) : weight (liftMask T) = weight T := by
  unfold weight ground
  rw [List.finRange_succ_last,List.filter_append,List.filter_map,List.length_append,
    List.length_map]
  have eq : liftMask T ∘ Fin.castSucc = T := funext (lift_cast T)
  simp [eq,lift_last]

theorem cover_old {F : Fam (n+1)} {T : Centres n}
    (cov : ∀ a ∈ edges n 8, deletion F a = star T a)
    {e : E (n+1)} (me : InFam 8 F e) (out : Fin.last n ∉ e) :
    star (liftMask T) e = true := by
  rcases List.mem_append.mp ((partition n 7).mem_iff.mp me.1) with m|m
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,hx,tx⟩ := (hit T a).mp ((cov _ ha).symm.trans me.2)
    exact (hit _ _).mpr ⟨x.castSucc,List.mem_map_of_mem hx,(lift_cast _ _).trans tx⟩
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact False.elim (out (by simp [top]))

/-- An edge outside the lifted triple would supply an exterior in
the deletion, by replacing its last label if necessary. -/
theorem lift_full {F : Fam (n+1)} (hn : 33 ≤ n) (cl : Closed 8 F 0)
    (sz : size 8 F = B (n+1) 8) (full : Full 8 (deletion F)) : Full 8 F := by
  obtain ⟨T,ht,cov⟩ := full
  apply fill_cover sz ((lift_weight T).trans ht)
  intro e me
  by_cases out : Fin.last n ∉ e
  · exact cover_old cov me out
  rcases List.mem_append.mp ((partition n 7).mem_iff.mp me.1) with m|m
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact False.elim (out (last_out a))
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
  have ma : InFam 7 (link F) a := ⟨ha,me.2⟩
  obtain ⟨xs,_,l,sep⟩ := fresh (a ++ (ground n).filter T) 1 (by
    unfold weight at ht
    rw [List.length_append,len ha,ht]; omega)
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp l
  have xa : x ∉ a := fun h => sep x (by simp) (by simp [h])
  have tx : T x ≠ true := fun h => sep x (by simp) (by simp [mem_ground,h])
  have mx := extend_member cl ma xa
  have lx : Fin.last n ∉ extend a x := by
    rw [extend_mem xa]
    exact fun h => h.elim (Ne.symm (cast_ne_last x)) (last_out a)
  obtain ⟨z,hz,tz⟩ := (hit _ _).mp (cover_old cov mx lx)
  rcases (extend_mem xa _).mp hz with rfl|m
  · exact False.elim (tx ((lift_cast T x).symm.trans tz))
  · exact (hit _ _).mpr ⟨z,List.mem_append.mpr (Or.inl m),tz⟩

theorem exact_step (hn : 33 ≤ n) (del : Exact n 8) (lnk : Upper n 7) :
    Exact (n+1) 8 := by
  intro F nf
  obtain ⟨G,ng,sz,back,cl⟩ := shift8 (by omega) nf
  obtain ⟨hd,eq⟩ := del _ (deletion_free ng)
  have hl := lnk _ (link_free cl ng (by omega))
  have split := size_split G 7
  have pascal := B_pascal n 7 (by omega)
  change size 8 G = size 8 (deletion G) + size 7 (link G) at split
  change B (n+1) 8 = B n 8 + B n 7 at pascal
  refine ⟨by omega,?_,full_size⟩
  intro e
  exact back (lift_full hn cl (sz.trans e) (eq.mp (by omega)))

theorem exact33_iff : Leaves.Exact33 ↔ Exact 33 8 := by
  have num : B 33 8 = 8031231 := target33
  constructor
  · intro h F nf
    rw [num]
    exact h F nf
  · intro h F nf
    rw [← num]
    exact h F nf

theorem lift_all (base : Leaves.Exact33) (rank7 : ∀ n, 33 ≤ n → Upper n 7) :
    ∀ n, 33 ≤ n → Exact n 8 := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact exact33_iff.mp base
  | succ k ih => exact exact_step (n:=33+k) (Nat.le_add_right _ _) ih (rank7 _ (Nat.le_add_right _ _))

def value (n : Nat) := if n ≤ 31 then binom n 8 else if n = 32 then binom 31 8 else B n 8

theorem attained (n : Nat) : Attained n 8 (value n) := by
  unfold value
  split
  · exact (below (n:=n) (r:=8) (by omega)).2
  split
  · subst n; exact at32.2
  · exact sharp (by omega) 8

theorem small (n : Nat) (hn : n ≤ 32) : Maximum n 8 (value n) := by
  unfold value
  split
  · exact below (by omega)
  · have eq : n = 32 := by omega
    subst n
    exact at32

end EMC.General
