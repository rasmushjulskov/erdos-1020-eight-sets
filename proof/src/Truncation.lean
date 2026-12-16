import Reservations
namespace EMC.U.Projection.Concrete
open Sampling Deadline
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n r : Nat} {f : Frame n} {u : Small n} {bs : List (Band n)} {b : Band n} {x : Edge}

theorem enough_step (h : Enough u (b::bs) x) :
    b.debt u ≤ cnt b.cut x := by
  have e := h b.cut
  rw [total,dueBy,ite_eq_left (Nat.le_refl _)] at e
  omega

theorem next_supply (asc : Asc x) (h : Enough u (b::bs) x)
    (order : ∀ c ∈ bs, b.cut ≤ c.cut) : Enough u bs (latest (b.step u) x) := by
  intro t
  by_cases le : b.cut ≤ t
  · have e := h t
    rw [total,dueBy,ite_eq_left le] at e
    rw [prefix_latest _ asc (enough_step h)]
    change total bs (dueBy u t) ≤ if t ≤ b.cut then min (cnt t x) (cnt b.cut x - b.debt u) else cnt t x - b.debt u
    by_cases q : t ≤ b.cut
    · have eq := Nat.le_antisymm le q
      subst t
      rw [ite_eq_left (Nat.le_refl _)]
      omega
    · rw [ite_eq_right q]
      omega
  · rw [Sampling.congr bs (g:=fun _ => 0) (fun c hc => by
      exact ite_eq_right (fun k => le (Nat.le_trans (order c hc) k))),const,Nat.mul_zero]
    exact Nat.zero_le _

def cancelled (s : Motion) (t : Nat) (u : Small n) (b : Band n) :=
  if (s.act.go b.last).val < t then b.debt u else 0

theorem removal {x y : Edge} (sub : y.Sublist x) (p q : Point → Bool)
    (le : ∀ a, p a = true → q a = true) :
    (x.filter p).length + (y.filter q).length ≤ (y.filter p).length + (x.filter q).length := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    simp only [List.filter_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> first | omega | (rename_i l r; exact False.elim (r (le a l)))
  | cons_cons a _ ih =>
    simp only [List.filter_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem removed (s : Motion) (t : Nat) (asc : Asc x) (enough : b.debt u ≤ cnt b.cut x) :
    cnt t ((latest (b.step u) x).map s.act.go) + cancelled s t u b ≤ cnt t (x.map s.act.go) := by
  have sub := latest_sub (b.step u) x
  unfold cancelled
  split
  · rename_i le
    have e := removal sub (first b.cut) ((first t) ∘ s.act.go) (fun a ha =>
      decide_eq_true (Nat.lt_of_lt_of_le (s.early (y:=b.last) (of_decide_eq_true ha))
        (Nat.le_trans (by rw [← s.stays b.last]; exact (site_bounds _).1) (Nat.le_of_lt le))))
    have eq := prefix_latest (b.step u) asc enough b.cut
    simp only [Band.step,ite_eq_left (Nat.le_refl _),Nat.min_eq_right (Nat.sub_le _ _)] at eq
    rw [cnt,cnt] at eq
    simp only [cnt,List.filter_map,List.length_map]
    unfold cnt at enough
    unfold Band.step at e ⊢
    omega
  · rw [Nat.add_zero]
    exact ((sub.map _).filter _).length_le

theorem route_valid (asc : Asc x) (h : Enough u bs x)
    (order : bs.Pairwise fun b c => b.cut ≤ c.cut) :
    (route u bs x).Sublist x ∧
    (route u bs x).length + total bs (fun b => b.debt u) = x.length ∧
    ∀ (s : Motion) (t : Nat),
      cnt t ((route u bs x).map s.act.go) + total bs (cancelled s t u) ≤ cnt t (x.map s.act.go) := by
  induction bs generalizing x with
  | nil => exact ⟨.refl _,Nat.add_zero _,fun _ _ => Nat.le_refl _⟩
  | cons b bs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp order
    have y := latest_sub (b.step u) x
    obtain ⟨sub,sz,cut⟩ := ih (List.Pairwise.sublist y asc) (next_supply asc h le) tail
    have supply := enough_step h
    change (route u bs (latest (b.step u) x)).Sublist x ∧ _
    refine ⟨sub.trans y,?_,?_⟩
    · change (route u bs (latest (b.step u) x)).length + _ = _
      rw [total]
      have size : (latest (b.step u) x).length + b.debt u = x.length := by
        have lim : cnt b.cut x ≤ x.length := List.length_filter_le _ _
        simp only [latest,Band.step,List.length_append,List.length_take,List.length_drop]
        omega
      omega
    · intro s t
      change cnt t ((route u bs (latest (b.step u) x)).map s.act.go) + _ ≤ _
      rw [total]
      have a := cut s t
      have q := removed s t asc supply
      omega

theorem output_valid (h : Valid r f) (hu : u ∈ ground n r) :
    output f u ∈ allEdges ∧ ∀ (s : Motion) (t : Nat),
      cnt t ((output f u).map s.act.go) + total f.bands (cancelled s t u) ≤
        cnt t ((raw f u).map s.act.go) := by
  have nd := h.distinct.sublist (raw_sub f hu)
  have p := General.canon_perm nd
  have full : (General.canon (raw f u)).Sublist points := List.filter_sublist
  have asc : Asc (General.canon (raw f u)) := List.Pairwise.sublist full
    (show Asc points by unfold Asc; decide +kernel)
  obtain ⟨sub,sz,le⟩ := route_valid asc (initial_supply h hu) h.ordered
  refine ⟨(mem_picks _ _ _).mpr ⟨sub.trans full,?_⟩,?_⟩
  · rw [p.length_eq,raw_len,((mem_picks _ _ _).mp hu).2,h.count] at sz
    exact Nat.add_right_cancel sz
  · intro s t
    unfold cnt
    rw [← ((p.map _).filter _).length_eq]
    exact le s t
end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.output_valid
