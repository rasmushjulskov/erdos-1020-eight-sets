import Transit
namespace EMC.U.Assembly.Transit
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem adjacent0 (k : Nat) (ok : canMove 0 k = true) :
    Order.Dom (bucket k) (bucket (k - delta 0)) := by
  have cond : 0 < k / 8 % 8 ∧ k / 8 % 8 ≤ 4 ∧ k / 1 % 8 < 2 := by
    simp only [canMove,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2⟩
  have sa : plan k = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8 - 1 + 1), ([31, 32], k / 1 % 8)] := by
    simp only [plan,Nat.div_one,Nat.sub_add_cancel cond.1]
  have sb : plan (k - delta 0) = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8 - 1), ([31, 32], k / 1 % 8 + 1)] := by
    change plan (k - 7) = _
    simp only [plan,List.cons.injEq,Prod.mk.injEq,true_and,and_true,Nat.div_one]
    omega
  rw [bucket,bucket,sa,sb]
  exact Order.adjacent_blocks (b:=[27, 28, 29, 30]) (d:=[31, 32]) (i:=k / 8 % 8 - 1) (j:=k / 1 % 8)
    (by decide +kernel) (show k / 8 % 8 - 1 < 4 by omega) cond.2.2 [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8)] []

theorem adjacent1 (k : Nat) (ok : canMove 1 k = true) :
    Order.Dom (bucket k) (bucket (k - delta 1)) := by
  have cond : 0 < k / 64 % 8 ∧ k / 64 % 8 ≤ 4 ∧ k / 8 % 8 < 4 := by
    simp only [canMove,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2⟩
  have sa : plan k = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8 - 1 + 1), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    simp only [plan,Nat.div_one,Nat.sub_add_cancel cond.1]
  have sb : plan (k - delta 1) = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8 - 1), ([27, 28, 29, 30], k / 8 % 8 + 1), ([31, 32], k / 1 % 8)] := by
    change plan (k - 56) = _
    simp only [plan,List.cons.injEq,Prod.mk.injEq,true_and,and_true,Nat.div_one]
    omega
  rw [bucket,bucket,sa,sb]
  exact Order.adjacent_blocks (b:=[23, 24, 25, 26]) (d:=[27, 28, 29, 30]) (i:=k / 64 % 8 - 1) (j:=k / 8 % 8)
    (by decide +kernel) (show k / 64 % 8 - 1 < 4 by omega) cond.2.2 [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8)] [([31, 32], k / 1 % 8)]

theorem adjacent2 (k : Nat) (ok : canMove 2 k = true) :
    Order.Dom (bucket k) (bucket (k - delta 2)) := by
  have cond : 0 < k / 512 % 8 ∧ k / 512 % 8 ≤ 4 ∧ k / 64 % 8 < 4 := by
    simp only [canMove,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2⟩
  have sa : plan k = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8 - 1 + 1), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    simp only [plan,Nat.div_one,Nat.sub_add_cancel cond.1]
  have sb : plan (k - delta 2) = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8 - 1), ([23, 24, 25, 26], k / 64 % 8 + 1), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    change plan (k - 448) = _
    simp only [plan,List.cons.injEq,Prod.mk.injEq,true_and,and_true,Nat.div_one]
    omega
  rw [bucket,bucket,sa,sb]
  exact Order.adjacent_blocks (b:=[19, 20, 21, 22]) (d:=[23, 24, 25, 26]) (i:=k / 512 % 8 - 1) (j:=k / 64 % 8)
    (by decide +kernel) (show k / 512 % 8 - 1 < 4 by omega) cond.2.2 [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8)] [([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)]

theorem adjacent3 (k : Nat) (ok : canMove 3 k = true) :
    Order.Dom (bucket k) (bucket (k - delta 3)) := by
  have cond : 0 < k / 4096 % 8 ∧ k / 4096 % 8 ≤ 4 ∧ k / 512 % 8 < 4 := by
    simp only [canMove,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2⟩
  have sa : plan k = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8 - 1 + 1), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    simp only [plan,Nat.div_one,Nat.sub_add_cancel cond.1]
  have sb : plan (k - delta 3) = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8 - 1), ([19, 20, 21, 22], k / 512 % 8 + 1), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    change plan (k - 3584) = _
    simp only [plan,List.cons.injEq,Prod.mk.injEq,true_and,and_true,Nat.div_one]
    omega
  rw [bucket,bucket,sa,sb]
  exact Order.adjacent_blocks (b:=[15, 16, 17, 18]) (d:=[19, 20, 21, 22]) (i:=k / 4096 % 8 - 1) (j:=k / 512 % 8)
    (by decide +kernel) (show k / 4096 % 8 - 1 < 4 by omega) cond.2.2 [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8)] [([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)]

theorem adjacent4 (k : Nat) (ok : canMove 4 k = true) :
    Order.Dom (bucket k) (bucket (k - delta 4)) := by
  have cond : 0 < k / 32768 % 8 ∧ k / 32768 % 8 ≤ 4 ∧ k / 4096 % 8 < 4 := by
    simp only [canMove,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2⟩
  have sa : plan k = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8 - 1 + 1), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    simp only [plan,Nat.div_one,Nat.sub_add_cancel cond.1]
  have sb : plan (k - delta 4) = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8 - 1), ([15, 16, 17, 18], k / 4096 % 8 + 1), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    change plan (k - 28672) = _
    simp only [plan,List.cons.injEq,Prod.mk.injEq,true_and,and_true,Nat.div_one]
    omega
  rw [bucket,bucket,sa,sb]
  exact Order.adjacent_blocks (b:=[11, 12, 13, 14]) (d:=[15, 16, 17, 18]) (i:=k / 32768 % 8 - 1) (j:=k / 4096 % 8)
    (by decide +kernel) (show k / 32768 % 8 - 1 < 4 by omega) cond.2.2 [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8)] [([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)]

theorem adjacent5 (k : Nat) (ok : canMove 5 k = true) :
    Order.Dom (bucket k) (bucket (k - delta 5)) := by
  have cond : 0 < k / 262144 % 8 ∧ k / 262144 % 8 ≤ 4 ∧ k / 32768 % 8 < 4 := by
    simp only [canMove,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2⟩
  have sa : plan k = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8 - 1 + 1), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    simp only [plan,Nat.div_one,Nat.sub_add_cancel cond.1]
  have sb : plan (k - delta 5) = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8 - 1), ([11, 12, 13, 14], k / 32768 % 8 + 1), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    change plan (k - 229376) = _
    simp only [plan,List.cons.injEq,Prod.mk.injEq,true_and,and_true,Nat.div_one]
    omega
  rw [bucket,bucket,sa,sb]
  exact Order.adjacent_blocks (b:=[7, 8, 9, 10]) (d:=[11, 12, 13, 14]) (i:=k / 262144 % 8 - 1) (j:=k / 32768 % 8)
    (by decide +kernel) (show k / 262144 % 8 - 1 < 4 by omega) cond.2.2 [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8)] [([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)]

theorem adjacent6 (k : Nat) (ok : canMove 6 k = true) :
    Order.Dom (bucket k) (bucket (k - delta 6)) := by
  have cond : 0 < k / 2097152 % 8 ∧ k / 2097152 % 8 ≤ 4 ∧ k / 262144 % 8 < 4 := by
    simp only [canMove,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2⟩
  have sa : plan k = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8 - 1 + 1), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    simp only [plan,Nat.div_one,Nat.sub_add_cancel cond.1]
  have sb : plan (k - delta 6) = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8 - 1), ([7, 8, 9, 10], k / 262144 % 8 + 1), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    change plan (k - 1835008) = _
    simp only [plan,List.cons.injEq,Prod.mk.injEq,true_and,and_true,Nat.div_one]
    omega
  rw [bucket,bucket,sa,sb]
  exact Order.adjacent_blocks (b:=[3, 4, 5, 6]) (d:=[7, 8, 9, 10]) (i:=k / 2097152 % 8 - 1) (j:=k / 262144 % 8)
    (by decide +kernel) (show k / 2097152 % 8 - 1 < 4 by omega) cond.2.2 [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8)] [([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)]

theorem adjacent7 (k : Nat) (ok : canMove 7 k = true) :
    Order.Dom (bucket k) (bucket (k - delta 7)) := by
  have cond : 0 < k / 16777216 % 8 ∧ k / 16777216 % 8 ≤ 1 ∧ k / 2097152 % 8 < 4 := by
    simp only [canMove,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2⟩
  have sa : plan k = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8 - 1 + 1), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    simp only [plan,Nat.div_one,Nat.sub_add_cancel cond.1]
  have sb : plan (k - delta 7) = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8 - 1), ([3, 4, 5, 6], k / 2097152 % 8 + 1), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    change plan (k - 14680064) = _
    simp only [plan,List.cons.injEq,Prod.mk.injEq,true_and,and_true,Nat.div_one]
    omega
  rw [bucket,bucket,sa,sb]
  exact Order.adjacent_blocks (b:=[2]) (d:=[3, 4, 5, 6]) (i:=k / 16777216 % 8 - 1) (j:=k / 2097152 % 8)
    (by decide +kernel) (show k / 16777216 % 8 - 1 < 1 by omega) cond.2.2 [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8)] [([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)]

theorem adjacent8 (k : Nat) (ok : canMove 8 k = true) :
    Order.Dom (bucket k) (bucket (k - delta 8)) := by
  have cond : 0 < k / 134217728 % 8 ∧ k / 134217728 % 8 ≤ 1 ∧ k / 16777216 % 8 < 1 := by
    simp only [canMove,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2⟩
  have sa : plan k = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8 - 1 + 1), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    simp only [plan,Nat.div_one,Nat.sub_add_cancel cond.1]
  have sb : plan (k - delta 8) = [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8 - 1), ([2], k / 16777216 % 8 + 1), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    change plan (k - 117440512) = _
    simp only [plan,List.cons.injEq,Prod.mk.injEq,true_and,and_true,Nat.div_one]
    omega
  rw [bucket,bucket,sa,sb]
  exact Order.adjacent_blocks (b:=[1]) (d:=[2]) (i:=k / 134217728 % 8 - 1) (j:=k / 16777216 % 8)
    (by decide +kernel) (show k / 134217728 % 8 - 1 < 1 by omega) cond.2.2 [([0], k / 1073741824 % 8)] [([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)]

theorem adjacent9 (k : Nat) (ok : canMove 9 k = true) :
    Order.Dom (bucket k) (bucket (k - delta 9)) := by
  have cond : 0 < k / 1073741824 % 8 ∧ k / 1073741824 % 8 ≤ 1 ∧ k / 134217728 % 8 < 1 := by
    simp only [canMove,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,ok.2⟩
  have sa : plan k = [([0], k / 1073741824 % 8 - 1 + 1), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    simp only [plan,Nat.div_one,Nat.sub_add_cancel cond.1]
  have sb : plan (k - delta 9) = [([0], k / 1073741824 % 8 - 1), ([1], k / 134217728 % 8 + 1), ([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)] := by
    change plan (k - 939524096) = _
    simp only [plan,List.cons.injEq,Prod.mk.injEq,true_and,and_true,Nat.div_one]
    omega
  rw [bucket,bucket,sa,sb]
  exact Order.adjacent_blocks (b:=[0]) (d:=[1]) (i:=k / 1073741824 % 8 - 1) (j:=k / 134217728 % 8)
    (by decide +kernel) (show k / 1073741824 % 8 - 1 < 1 by omega) cond.2.2 [] [([2], k / 16777216 % 8), ([3, 4, 5, 6], k / 2097152 % 8), ([7, 8, 9, 10], k / 262144 % 8), ([11, 12, 13, 14], k / 32768 % 8), ([15, 16, 17, 18], k / 4096 % 8), ([19, 20, 21, 22], k / 512 % 8), ([23, 24, 25, 26], k / 64 % 8), ([27, 28, 29, 30], k / 8 % 8), ([31, 32], k / 1 % 8)]

theorem adjacent {d k} (hd : d ∈ axes) (ok : canMove d k = true) :
    Order.Dom (bucket k) (bucket (k - delta d)) := by
  simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact adjacent0 _ ok
  · exact adjacent1 _ ok
  · exact adjacent2 _ ok
  · exact adjacent3 _ ok
  · exact adjacent4 _ ok
  · exact adjacent5 _ ok
  · exact adjacent6 _ ok
  · exact adjacent7 _ ok
  · exact adjacent8 _ ok
  · exact adjacent9 _ ok
end EMC.U.Assembly.Transit
