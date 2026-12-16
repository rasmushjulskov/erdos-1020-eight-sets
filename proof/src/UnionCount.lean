import ConeCount

namespace EMC.General.Cone
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {n r : Nat}

def join : E n → E n → E n
  | x::xs, y::ys => (if x.val ≤ y.val then y else x) :: join xs ys
  | _, _ => []

theorem join_sorted (a b : E n) (sa : sorted a) (sb : sorted b) :
    sorted (join a b) ∧ ∀ x ∈ join a b, ∃ u ∈ a, ∃ v ∈ b, x.val = max u.val v.val := by
  induction a generalizing b with
  | nil => simp [join,sorted]
  | cons u a ih =>
    cases b with
    | nil => simp [join,sorted]
    | cons v b =>
      obtain ⟨hu,ta⟩ := List.pairwise_cons.mp sa
      obtain ⟨hv,tb⟩ := List.pairwise_cons.mp sb
      obtain ⟨st,desc⟩ := ih _ ta tb
      have maxeq : (if u.val ≤ v.val then v else u).val = max u.val v.val := by
        split <;> omega
      rw [join]
      constructor
      · refine List.pairwise_cons.mpr ⟨?_,st⟩
        intro z hz
        obtain ⟨i,hi,j,hj,eq⟩ := desc z hz
        have := hu i hi
        have := hv j hj
        omega
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|h
        · exact ⟨u,by simp,v,by simp,maxeq⟩
        · obtain ⟨i,hi,j,hj,eq⟩ := desc z h
          exact ⟨i,by simp [hi],j,by simp [hj],eq⟩

theorem join_len (a b : E n) (eq : a.length = b.length) : (join a b).length = a.length := by
  induction a generalizing b with
  | nil => rfl
  | cons u a ih =>
    cases b with
    | nil => simp at eq
    | cons v b => simp only [join,List.length_cons,ih _ (Nat.succ.inj eq)]

theorem join_bit (a b : E n) (eq : a.length = b.length) (c : E n) :
    before (join a b) c = (before a c && before b c) := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp [join,before] at *
  | cons u a ih =>
    cases b with
    | nil => simp at eq
    | cons v b =>
      cases c with
      | nil => rfl
      | cons w c =>
        simp only [join,before,ih _ (Nat.succ.inj eq)]
        have h : decide ((if u.val ≤ v.val then v else u).val ≤ w.val) =
            (decide (u.val ≤ w.val) && decide (v.val ≤ w.val)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true,decide_eq_true_eq]
          split <;> omega
        rw [h]
        simp only [Bool.and_assoc,Bool.and_left_comm]

def live (L : List (E n)) (a : E n) := L.all fun e => !(before e a)
def cone : List (E n) → E n → Nat
  | [], e => volume 0 e
  | x::xs, e => cone xs e - cone xs (join e x)

def remaining (r : Nat) : List (E n) → Nat
  | [] => binom n r
  | x::xs => remaining r xs - cone xs x

theorem minus {α : Type} (xs : List α) (P Q : α → Bool) :
    (xs.filter fun a => P a && !(Q a)).length =
    (xs.filter P).length - (xs.filter fun a => P a && Q a).length := by
  have h := complementary (xs.filter P) Q
  rw [List.filter_filter,List.filter_filter] at h
  simpa only [Bool.and_comm] using Nat.eq_sub_of_add_eq' h

theorem cone_eq {F : Fam n} (L : List (E n)) (abs : Exclusions r F L)
    (e : E n) (s : sorted e) (l : e.length = r) :
    cone L e = ((edges n r).filter (fun a => live L a && before e a)).length := by
  induction L generalizing e with
  | nil =>
    rw [cone,volume_eq _ s]
    simp [ways,l,edges,live]
  | cons x xs ih =>
    obtain ⟨hx,_⟩ := abs x (by simp)
    have rest : Exclusions r F xs := fun b hb => abs b (List.mem_cons_of_mem _ hb)
    have eq := l.trans (len hx).symm
    rw [cone,ih rest e s l,ih rest _ (join_sorted e x s (sorted_edge hx)).1 ((join_len _ _ eq).trans l)]
    have eq1 : (fun a => live xs a && before (join e x) a) =
        (fun a => (live xs a && before e a) && before x a) := by
      funext a
      rw [join_bit e x eq,Bool.and_assoc]
    have eq2 : (fun a => live (x::xs) a && before e a) =
        (fun a => (live xs a && before e a) && !(before x a)) := by
      funext a
      simp only [live,List.all_cons,Bool.and_left_comm,Bool.and_comm]
    rw [eq1,eq2,minus _ (fun a => live xs a && before e a) (before x)]

theorem remaining_eq {F : Fam n} (L : List (E n)) (abs : Exclusions r F L) :
    remaining r L = survivors n r L := by
  induction L with
  | nil =>
    rw [remaining,survivors,List.filter_eq_self.mpr (by simp),edges_len]
  | cons x xs ih =>
    obtain ⟨hx,_⟩ := abs x (by simp)
    have rest : Exclusions r F xs := fun b hb => abs b (List.mem_cons_of_mem _ hb)
    rw [remaining,ih rest,cone_eq xs rest x (sorted_edge hx) (len hx)]
    change ((edges n r).filter (live xs)).length - _ = ((edges n r).filter (live (x::xs))).length
    have eq : live (x::xs) = fun a => live xs a && !(before x a) := by
      funext a
      simp [live,Bool.and_comm]
    rw [eq,minus _ (live xs) (before x)]

theorem close {F : Fam n} (sh : Shifted r F) {L : List (E n)}
    (abs : Exclusions r F L) (cnt : remaining r L ≤ B n r) : size r F ≤ B n r :=
  leaf sh abs (Nat.le_trans (Nat.le_of_eq (remaining_eq L abs).symm) cnt)

def apartBit (a b : E n) := a.all (fun x => decide (x ∉ b))
theorem apartBit_spec {a b : E n} (h : apartBit a b = true) : Apart a b :=
  fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)

def valid (r : Nat) (a : E n) := decide (a.Sublist (ground n) ∧ a.length = r)
theorem valid_spec {a : E n} (h : valid r a = true) : a ∈ edges n r :=
  (mem_picks _ _ _).mpr (of_decide_eq_true h)

def check (r : Nat) (a b c d : E n) :=
  valid r a && valid r b && valid r c && valid r d && apartBit a b && apartBit a c &&
  apartBit a d && apartBit b c && apartBit b d && apartBit c d

theorem node {F : Fam n} (nf : Free r F) {L : List (E n)} (abs : Exclusions r F L)
    (a b c d : E n) (good : check r a b c d = true)
    (ca : Exclusions r F (a::L) → size r F ≤ B n r)
    (cb : Exclusions r F (b::L) → size r F ≤ B n r)
    (cc : Exclusions r F (c::L) → size r F ≤ B n r)
    (cD : Exclusions r F (d::L) → size r F ≤ B n r) : size r F ≤ B n r := by
  simp only [check,Bool.and_eq_true] at good
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,ab⟩,ac⟩,ad⟩,bc⟩,bd⟩,cd⟩ := good
  exact branch nf abs a b c d (valid_spec ha) (valid_spec hb)
    (valid_spec hc) (valid_spec hd) (apartBit_spec ab) (apartBit_spec ac)
    (apartBit_spec ad) (apartBit_spec bc) (apartBit_spec bd) (apartBit_spec cd) ca cb cc cD

end EMC.General.Cone
