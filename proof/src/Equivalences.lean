import Base34

/-! The exact mathematical obligations for the maximum and for rigidity
can both be expressed on only 33 points. -/
namespace EMC.Leaves
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- All 8-sets on the first eleven points precede the first exterior. -/
theorem first_eleven {a : Edge} (ha : a ∈ allEdges) (small : ∀ x ∈ a, x.val < 11) :
    Earlier a E0 := by
  have l := General.len (n:=33) (r:=8) ha
  have order := General.sorted_edge (n:=33) (r:=8) ha
  rcases a with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,_|⟨h,t⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at l
  subst t
  have ht := small h (by simp)
  simp only [General.sorted,List.pairwise_cons,List.forall_mem_cons] at order
  simp [E0,Earlier]
  omega

theorem exterior_not_full {F : Family} (sh : Shifted F) (ex : Exterior F) : ¬FullStar F := by
  rintro ⟨T,ht,eq⟩
  let L : Edge := [0,1,2,3,4,5,6,7,8,9,10]
  have sub : L.Sublist points := by decide +kernel
  have inc : (L.filter T).Sublist (points.filter T) := sub.filter T
  have split := complementary L T
  have bound : (L.filter T).length ≤ 3 := Nat.le_trans inc.length_le (Nat.le_of_eq ht)
  let pool := L.filter fun x => !(T x)
  have room : 8 ≤ pool.length := by
    change (L.filter T).length + pool.length = 11 at split
    omega
  let a := pool.take 8
  have ap : a.Sublist pool := List.take_sublist _ _
  have al : a.Sublist L := ap.trans List.filter_sublist
  have ha : a ∈ allEdges := (mem_picks _ _ _).mpr
    ⟨al.trans sub,by simp [a,Nat.min_eq_left room]⟩
  have low : ∀ x ∈ L, x.val < 11 := by decide +kernel
  have fa := sh a E0 ha ⟨by rw [allEdges,mem_picks]; decide +kernel,exterior_forces sh ex⟩
    (first_eleven ha (fun _ hx => low _ (al.subset hx)))
  have hit : General.star T a = true := (eq a ha).symm.trans fa
  obtain ⟨x,hx,tx⟩ := (General.hit _ _).mp hit
  have no := (List.mem_filter.mp (ap.subset hx)).2
  simp [tx] at no

theorem strict_iff_exact : Strict33 ↔ Exact33 := by
  refine ⟨exact_of_strict,?_⟩
  intro base F sh nf ex
  obtain ⟨le,eq⟩ := base F nf
  exact Nat.lt_of_le_of_ne le (fun h => exterior_not_full sh ex (eq.mp h))

end EMC.Leaves

namespace EMC.Sets
open General
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem value33 : value 33 = 8031231 := target33

theorem upper_iff (n : Nat) (hn : 33 ≤ n) : Largest n (value n) ↔ Upper n 8 := by
  have eq : value n = B n 8 := by simp [value,show ¬n ≤ 31 by omega,show n ≠ 32 by omega]
  constructor
  · intro mx F nf
    have le := mx.1 (decode F) (fun _ h => h.1) (decoded_free nf)
    rwa [eq,decoded_count] at le
  · intro h
    refine ⟨?_,attainment n⟩
    intro F _ nf
    rw [encoded_count,eq]
    exact h _ (encoded_free nf)

theorem classified33_iff : Classified 33 ↔ Leaves.Exact33 := by
  constructor
  · intro h F nf
    have le := h.1.1 (decode F) (fun _ m => m.1) (decoded_free nf)
    rw [decoded_count,value33] at le
    refine ⟨le,?_,full_card⟩
    intro sz
    have mx : cardinal (decode F) = value 33 := by rw [decoded_count,value33]; exact sz
    have eq := (h.2 (decode F) (fun _ m => m.1) (decoded_free nf)).mp mx
    have isStar : IsTripleStar (decode F) := by simpa [Extremizers] using eq
    obtain ⟨T,ht,full⟩ := (star_iff (fun _ m => m.1)).mpr isStar
    refine ⟨T,ht,?_⟩
    intro a ha
    have bit := full a ha
    have e : encode (decode F) a = F a := by
      simp [encode,decode,count_edge (n:=33) ha,to_list (n:=33) ha]
    rw [e] at bit
    exact bit
  · exact fun base => classified_of_result 33 (all_of_33 base 33)

theorem all_largest_iff : (∀ n, Largest n (value n)) ↔ Largest 33 8031231 := by
  rw [← value33]
  constructor
  · exact fun h => h 33
  intro h n
  by_cases hn : n ≤ 32
  · exact at_most_32 n hn
  by_cases m : n = 33
  · subst n; exact h
  have ceil : Leaves.Ceiling33 8031231 := by
    intro F _ nf _
    have le := (upper_iff 33 (by decide)).mp h F nf
    rw [target33] at le
    exact le
  exact (classified_from_34 ceil (by decide) n (by omega)).1

theorem all_classified_iff : (∀ n, Classified n) ↔ Leaves.Strict33 :=
  ⟨fun h => Leaves.strict_iff_exact.mpr (classified33_iff.mp (h 33)), classified_if_strict⟩

end EMC.Sets
