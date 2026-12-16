import Profiles
namespace EMC.U
open Deadline Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
abbrev Test := Point → Nat → Bool

def accept (p : Test) (q : Nat) (bs e : Edge) : Bool :=
  bs.all fun z => p z (q + cnt (z.val+1) e)

def ways (p : Test) : Nat → Plan → Nat
  | _, [] => 1
  | q, (b,k)::bs =>
    ((picks b k).filter (accept p q b)).length * ways p (q+k) bs

def testOn (p : Test) (e : Edge) := accept p 0 points e
def num (p : Test) (k : Nat) := ways p 0 (plan k)

theorem split_test (p : Test) (q : Nat) {a b x y : Edge}
    (ordered : (a ++ b).Pairwise fun i j => i.val < j.val)
    (hx : x.Sublist a) (hy : y.Sublist b) :
    accept p q (a ++ b) (x ++ y) =
      (accept p q a x && accept p (q+x.length) b y) := by
  obtain ⟨_,_,lt⟩ := List.pairwise_append.mp ordered
  have one : accept p q a (x++y) = accept p q a x := by
    apply Bool.eq_iff_iff.mpr
    rw [accept,accept,List.all_eq_true,List.all_eq_true]
    apply forall_congr'
    intro z
    apply forall_congr'
    intro hz
    have right : y.filter (first (z.val+1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro w hw h
      have := lt z hz w (hy.subset hw)
      have h' : w.val < z.val + 1 := of_decide_eq_true h
      omega
    simp [cnt,List.filter_append,right]
  have two : accept p q b (x++y) = accept p (q+x.length) b y := by
    apply Bool.eq_iff_iff.mpr
    rw [accept,accept,List.all_eq_true,List.all_eq_true]
    apply forall_congr'
    intro z
    apply forall_congr'
    intro hz
    have left : x.filter (first (z.val+1)) = x := by
      apply List.filter_eq_self.mpr
      intro w hw
      have := lt w (hx.subset hw) z hz
      exact decide_eq_true (by omega : w.val < z.val+1)
    simp only [cnt,List.filter_append,left,List.length_append,Nat.add_assoc]
  rw [← one,← two]
  exact List.all_append

theorem weighted (X : List Edge) (p : Edge → Bool) (k : Nat) :
    total X (fun x => if p x then k else 0) = (X.filter p).length * k := by
  rw [← restricted X p (fun _ => k),const]

theorem ways_count (p : Test) (q : Nat) (bs : Plan)
    (sorted : (sites bs).Pairwise fun i j => i.val < j.val) :
    ((realize bs).filter (accept p q (sites bs))).length = ways p q bs := by
  induction bs generalizing q with
  | nil => rfl
  | cons s bs ih =>
    rcases s with ⟨b,k⟩
    rw [sites_cons] at sorted
    have tail := (List.pairwise_append.mp sorted).2.1
    rw [← Sampling.count,realize,Draw.total_flat,ways,← weighted]
    apply Sampling.congr
    intro x hx
    rw [Witness.total_map]
    have eq {y : Edge} := split_test p q (y:=y) sorted (Witness.sub_free hx)
    rw [← ih _ tail,← Sampling.count]
    cases a : accept p q b x with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      conv => rhs; rw [← Nat.mul_zero (realize bs).length,← const]
      apply Sampling.congr
      intro y hy
      rw [sites_cons,eq (realize_mem hy).1,a]
      rfl
    | true =>
      simp only [↓reduceIte]
      apply Sampling.congr
      intro y hy
      rw [sites_cons,eq (realize_mem hy).1,a,Witness.length_free hx]
      rfl

theorem num_eq (p : Test) (k : Nat) :
    num p k = ((bucket k).filter (testOn p)).length := by
  rw [num,← ways_count p 0 _ (by rw [sites_plan]; decide +kernel),sites_plan]
  rfl

def both (p q : Test) : Test := fun i n => p i n && q i n
theorem test_both (p q : Test) (e : Edge) :
    testOn (both p q) e = (testOn p e && testOn q e) := by
  apply Bool.eq_iff_iff.mpr
  simp only [testOn,accept,both,List.all_eq_true,Bool.and_eq_true]
  exact ⟨fun h => ⟨fun i a => (h i a).1,fun i a => (h i a).2⟩,
    fun h i a => ⟨h.1 i a,h.2 i a⟩⟩

def either (p q : Test) (k : Nat) := num p k + num q k - num (both p q) k
def any3 (p q r : Test) (k : Nat) :=
  either p q k + num r k - either (both p r) (both q r) k

theorem union_count {α : Type} (p q : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter q).length -
      (xs.filter (fun x => p x && q x)).length =
      (xs.filter (fun x => p x || q x)).length := by
  suffices (xs.filter p).length + (xs.filter q).length =
      (xs.filter (fun x => p x || q x)).length +
      (xs.filter (fun x => p x && q x)).length by omega
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp <;> omega

theorem either_eq (p q : Test) (k : Nat) :
    either p q k = ((bucket k).filter fun e => testOn p e || testOn q e).length := by
  simp only [either,num_eq,show testOn (both p q) = _ from funext (test_both p q)]
  exact union_count _ _ _

theorem any3_eq (p q r : Test) (k : Nat) :
    any3 p q r k = ((bucket k).filter fun e => testOn p e || testOn q e || testOn r e).length := by
  simp only [any3,either_eq,num_eq,test_both]
  rw [show (fun e => testOn p e && testOn r e || testOn q e && testOn r e) =
      (fun e => (testOn p e || testOn q e) && testOn r e) by
        funext e; cases testOn p e <;> cases testOn q e <;> cases testOn r e <;> rfl]
  exact union_count _ _ _

end EMC.U
#print axioms EMC.U.num_eq
#print axioms EMC.U.any3_eq
