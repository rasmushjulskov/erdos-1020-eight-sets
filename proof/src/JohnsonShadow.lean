import Johnson

namespace EMC.Johnson
open Gram Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def V := picks Trace.tail 6
def inc (u a : Edge) : Int := if under u a then 1 else 0
def degree (A : List Edge) (u : Edge) := Z A (inc u)

theorem intersection_iff {a b u : Edge} (hb : b ∈ U) (hu : u ∈ V) :
    u.Sublist (a.filter (inside b)) ↔ u.Sublist a ∧ u.Sublist b := by
  constructor
  · intro h
    refine ⟨h.trans List.filter_sublist,?_⟩
    rw [← selected hb]
    apply List.sublist_filter_iff.mpr
    refine ⟨u,Witness.sub_free hu,Eq.symm (List.filter_eq_self.mpr ?_)⟩
    intro x hx
    exact (List.mem_filter.mp (h.subset hx)).2
  · rintro ⟨s,t⟩
    exact List.sublist_filter_iff.mpr
      ⟨u,s,Eq.symm (List.filter_eq_self.mpr (by intro x hx; simp [inside,t.subset hx]))⟩

theorem single_sum {a : Edge} (ha : a ∈ U) : Z V (fun u => inc u a) = 7 := by
  have h := sub_picks (show Trace.tail.Nodup by decide +kernel) (Witness.sub_free ha)
    6 (fun _ => 1)
  rw [const,Nat.mul_one,picks_length,Witness.length_free ha] at h
  have z := zcast V (fun u => if under u a then 1 else 0)
  rw [show total V (fun u => if under u a then 1 else 0) = 7 from h.symm] at z
  apply Eq.trans _ z
  apply zcongr
  intro u _
  cases h : under u a <;> simp [inc,h]

theorem double_sum {a b : Edge} (ha : a ∈ U) (hb : b ∈ U) :
    Z V (fun u => inc u a * inc u b) = (binom (meet b a) 6 : Int) := by
  let ab := a.filter (inside b)
  have st : ab.Sublist Trace.tail := List.Sublist.trans List.filter_sublist (Witness.sub_free ha)
  have h := sub_picks (show Trace.tail.Nodup by decide +kernel) st 6 (fun _ => 1)
  rw [const,Nat.mul_one,picks_length] at h
  have z := zcast V (fun u => if under u ab then 1 else 0)
  rw [show total V (fun u => if under u ab then 1 else 0) = binom (meet b a) 6 from h.symm] at z
  apply Eq.trans _ z
  apply zcongr
  intro u hu
  simp only [inc,under,decide_eq_true_eq,ab,intersection_iff hb hu]
  by_cases sa : u.Sublist a <;> by_cases sb : u.Sublist b <;> simp [sa,sb]

theorem sum_degree {A : List Edge} (sub : A ⊆ U) :
    Z V (degree A) = 7*(A.length : Int) := by
  unfold degree
  rw [zswap V A inc,zcongr A (g:=fun _ => 7) (fun a ha => single_sum (sub ha)),zconst]
  omega

theorem sum_square {A : List Edge} (sub : A ⊆ U) :
    Z V (fun u => degree A u * degree A u) = common A := by
  have expand (u : Edge) : degree A u * degree A u =
      Z A (fun a => Z A (fun b => inc u a * inc u b)) := by
    simp only [degree,zmul,zmul']
  have swap (a : Edge) :
      Z V (fun u => Z A (fun b => inc u a * inc u b)) =
      Z A (fun b => Z V (fun u => inc u a * inc u b)) :=
    zswap V A (fun u b => inc u a * inc u b)
  simp only [expand]
  rw [zswap V A (fun u a => Z A (fun b => inc u a * inc u b))]
  simp only [swap]
  exact zcongr A (fun a ha => zcongr A (fun b hb => double_sum (sub ha) (sub hb)))

theorem shadow_gap (A : List Edge) (nd : A.Nodup) (sub : A ⊆ U) (p : Edge → Bool)
    (has : ∀ a ∈ A, ∀ u ∈ picks a 6, p u = true) :
    609 * 1184040 * (A.length : Int) - 616 * (A.length : Int) * A.length ≤
      441 * 1184040 * (22 * ((V.filter p).length : Int) - 7 * A.length) := by
  have point : ∀ u ∈ V,
      0 ≤ degree A u * degree A u - 42 * degree A u + (if p u then 441 else 0) := by
    intro u hu
    by_cases ok : p u = true
    · simp [ok]
      have h := square (degree A u - 21)
      simp only [Int.sub_mul,Int.mul_sub] at h
      omega
    · have h : degree A u = 0 := by
        unfold degree
        rw [zcongr A (g:=fun _ => 0) (by
          intro a ha
          have out : ¬ u.Sublist a := fun e => ok (has a ha u
            ((mem_picks _ _ _).mpr ⟨e,Witness.length_free hu⟩))
          simp [inc,under,out]),zconst,Int.mul_zero]
      simp [ok,h]
  have sum := znonneg V point
  rw [zadd,zsub,zmul,sum_degree sub,sum_square sub,zcount] at sum
  have h := upper A nd sub
  simp only [Int.mul_sub,Int.mul_assoc] at h ⊢
  omega

theorem gap {G : Family} (sh : Shifted G) :
    609 * 1184040 * (Trace.single G 3 : Int) - 616 * (Trace.single G 3 : Int) * Trace.single G 3 ≤
      441 * 1184040 * (22 * (Trace.pair G 3 4 : Int) - 7 * Trace.single G 3) := by
  let A := U.filter fun a => G (3::a)
  have nd : A.Nodup := (picks_nodup (show Trace.tail.Nodup by decide +kernel) 7).sublist List.filter_sublist
  apply shadow_gap A nd List.filter_sublist.subset (fun u => G (3::4::u))
  intro a ha u hu
  obtain ⟨h,m⟩ := List.mem_filter.mp ha
  exact Trace.moved sh (by decide) (by decide) h hu m

end EMC.Johnson
