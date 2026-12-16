import Std

/- The last theorem is conditional on EMC.Lopez29, defined in the Dummy section. -/

/-! ## Certificate.lean -/

/-! Erdős 1020, the n = 33 near-cover calculation.
All variables are integers. One observation has four slots. Sample totals
are additive, so no independence or division of probabilities is needed.
The common unit for gain, a, b, f, g, T, L and hrow is 4 * 53820 * 1000.
Each residual has an additional factor of 1000. -/

namespace EMC
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

structure Ranks where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

/-- Sorted ranks in 0..5 with no allocation of distinct labels 1..4. -/
abbrev Allowed (r : Ranks) : Prop :=
  r.a ≤ r.b ∧ r.b ≤ r.c ∧ r.c ≤ r.d ∧ r.d ≤ 5 ∧
  ¬ (1 ≤ r.a ∧ 2 ≤ r.b ∧ 3 ≤ r.c ∧ 4 ≤ r.d)

def patterns : List Ranks :=
  let v := List.range 6
  (v.flatMap fun a => v.flatMap fun b => v.flatMap fun c =>
    v.map fun d => Ranks.mk a b c d).filter fun r => decide (Allowed r)

/-- The enumeration includes all and only the stated rank patterns. -/
theorem mem_patterns (r : Ranks) : r ∈ patterns ↔ Allowed r := by
  rcases r with ⟨a,b,c,d⟩
  simp only [patterns, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  dsimp only [Allowed] at h
  obtain ⟨hab,hbc,hcd,hd,_⟩ := h
  exact ⟨a,by omega,b,by omega,c,by omega,d,by omega,rfl⟩

theorem pattern_count : patterns.length = 84 := by decide +kernel

def hit (i t : Nat) : Int := if i ≤ t then 1 else 0
def Ranks.x (r : Ranks) (i : Nat) : Int :=
  hit i r.a + hit i r.b + hit i r.c + hit i r.d

/-- A dropped slot may complete a pair only when the other three ranks
fail to accommodate the three remaining labels in increasing order. -/
def fails (i j k a b c : Nat) : Int :=
  if i ≤ a ∧ j ≤ b ∧ k ≤ c then 0 else 1

def Ranks.cap (r : Ranks) (i j k : Nat) : Int :=
  fails i j k r.b r.c r.d + fails i j k r.a r.c r.d +
  fails i j k r.a r.b r.d + fails i j k r.a r.b r.c

/-- n is sample size, x and y count slots, kk and mm total N(N-1)
for ranks ≥4 and 1..3 respectively. holes counts missing edges with
at least three centres, summed over observations (before division by W). -/
structure Stats where
  n : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  kk : Int
  mm : Int
  y12 : Int
  y13 : Int
  y14 : Int
  y15 : Int
  y23 : Int
  y24 : Int
  y25 : Int
  y34 : Int
  y35 : Int
  y45 : Int
  holes : Int
  deriving Repr

def top (r : Ranks) : Stats :=
  let k := r.x 4
  let m := r.x 1 - k
  { n := 1
    x1 := r.x 1
    x2 := r.x 2
    x3 := r.x 3
    x4 := k
    x5 := r.x 5
    kk := k * (k-1)
    mm := m * (m-1)
    y12 := r.cap 3 4 5
    y13 := r.cap 2 4 5
    y14 := r.cap 2 3 5
    y15 := r.cap 2 3 4
    y23 := r.cap 1 4 5
    y24 := r.cap 1 3 5
    y25 := r.cap 1 3 4
    y34 := r.cap 1 2 5
    y35 := r.cap 1 2 4
    y45 := r.cap 1 2 3
    holes := 0 }

namespace Stats
def plus (s t : Stats) : Stats :=
  { n := s.n + t.n
    x1 := s.x1 + t.x1
    x2 := s.x2 + t.x2
    x3 := s.x3 + t.x3
    x4 := s.x4 + t.x4
    x5 := s.x5 + t.x5
    kk := s.kk + t.kk
    mm := s.mm + t.mm
    y12 := s.y12 + t.y12
    y13 := s.y13 + t.y13
    y14 := s.y14 + t.y14
    y15 := s.y15 + t.y15
    y23 := s.y23 + t.y23
    y24 := s.y24 + t.y24
    y25 := s.y25 + t.y25
    y34 := s.y34 + t.y34
    y35 := s.y35 + t.y35
    y45 := s.y45 + t.y45
    holes := s.holes + t.holes }

def m (s : Stats) := s.x1 - s.x4
def sumX (s : Stats) := s.x1 + s.x2 + s.x3 + s.x4 + s.x5
def sumY (s : Stats) :=
  s.y12 + s.y13 + s.y14 + s.y15 + s.y23 + s.y24 + s.y25 + s.y34 + s.y35 + s.y45
def gain (s : Stats) : Int :=
  1184040000 * s.sumX + 376740000 * s.sumY -
  129 * 215280000 * s.n + 4000 * (62000 * s.n - s.holes)
def outer (s : Stats) : Int := 1184040000 * (s.x4 + s.x5) + 376740000 * s.y45
def hrow (s : Stats) := s.gain - s.outer + (224808 - 62000) * 4000 * s.n
def f (s : Stats) (u : Int) := 215280000 * s.kk - 645840 * (100 + 9*u) * s.x4
def g (s : Stats) (u : Int) := 215280000 * s.mm - 645840 * (100 + 9*u) * s.m
def a (s : Stats) (u : Int) := 8611200 * u * s.n - 215280000 * s.x4
def b (s : Stats) (u : Int) := 8611200 * u * s.n - 215280000 * s.m
def lopez (x y n : Int) := 1184040000*x + 376740000*y - 902980*4000*n
def dropRow (x y : Int) := 53820000 * (x-y)

def r0 (s : Stats) := 1000*s.gain - 5793*s.f 9 - 282*s.hrow
def r1 (s : Stats) := 1000*s.gain - 3400*s.a 9 - 8750*s.f 20
def r2 (s : Stats) := 1000*s.gain - 1560*s.a 20 - 4000*s.f 30
def r3 (s : Stats) := 1000*s.gain - 3581*s.f 36 - 562*s.g 70
def r4 (s : Stats) := 1000*s.gain + 7183*s.a 48 - 190*s.f 48 - 2435*s.g 40
def r5 (s : Stats) := 1000*s.gain - 4578*s.b 40 - 3167*s.g 64
def r6 (s : Stats) := 1000*s.gain - 45*lopez s.x5 s.y12 s.n -
  1000*lopez s.x4 s.y15 s.n - 421*lopez s.x4 s.y25 s.n - 2128*s.g 32
def r7 (s : Stats) := 1000*s.gain - 2000*dropRow s.x1 s.y13 -
  5867*dropRow s.x3 s.y35 - 5200*s.a 48 - 10066*s.b 32 - 3600*s.g 52

abbrev Negative (s : Stats) : Prop :=
  s.r0 < 0 ∧ s.r1 < 0 ∧ s.r2 < 0 ∧ s.r3 < 0 ∧
  s.r4 < 0 ∧ s.r5 < 0 ∧ s.r6 < 0 ∧ s.r7 < 0

abbrev Basic (s : Stats) : Prop :=
  0 < s.n ∧ 0 ≤ s.x4 ∧ 0 ≤ s.m ∧ s.x1 ≤ 4*s.n

end Stats

def check (r : Ranks) : Bool := decide ((top r).Negative ∧ (top r).Basic)

/- The kernel evaluates all eight endpoint inequalities at all 84 patterns. -/
set_option maxHeartbeats 8000000 in
theorem finite_check : patterns.all check = true := by decide +kernel

theorem endpoints (r : Ranks) (hr : Allowed r) : (top r).Negative ∧ (top r).Basic := by
  have h := List.all_eq_true.mp finite_check r ((mem_patterns r).mpr hr)
  exact of_decide_eq_true h


namespace Stats
/-- A nonempty finite multiset of admissible endpoint observations. -/
inductive Sample : Stats → Prop where
  | one (r : Ranks) (hr : Allowed r) : Sample (top r)
  | join {s t : Stats} : Sample s → Sample t → Sample (s.plus t)

/-- The true totals have the same rank data. Every pair total may
decrease independently. Missing large traces cost a nonnegative amount. -/
structure Below (s t : Stats) : Prop where
  n : s.n = t.n
  x1 : s.x1 = t.x1
  x2 : s.x2 = t.x2
  x3 : s.x3 = t.x3
  x4 : s.x4 = t.x4
  x5 : s.x5 = t.x5
  kk : s.kk = t.kk
  mm : s.mm = t.mm
  y12 : s.y12 ≤ t.y12
  y13 : s.y13 ≤ t.y13
  y14 : s.y14 ≤ t.y14
  y15 : s.y15 ≤ t.y15
  y23 : s.y23 ≤ t.y23
  y24 : s.y24 ≤ t.y24
  y25 : s.y25 ≤ t.y25
  y34 : s.y34 ≤ t.y34
  y35 : s.y35 ≤ t.y35
  y45 : s.y45 ≤ t.y45
  holes : t.holes ≤ s.holes

/-- Addition of observations preserves strict negativity, without any
probabilistic independence assumption. -/
theorem sum_negative (s t : Stats) (hs : s.Negative) (ht : t.Negative) :
    (s.plus t).Negative := by
  rcases hs with ⟨s0,s1,s2,s3,s4,s5,s6,s7⟩
  rcases ht with ⟨t0,t1,t2,t3,t4,t5,t6,t7⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := Int.add_neg s0 t0
    simp [r0, hrow, outer, f, gain, sumX, sumY, plus] at h ⊢
    omega
  · have h := Int.add_neg s1 t1
    simp [r1, a, f, gain, sumX, sumY, plus] at h ⊢
    omega
  · have h := Int.add_neg s2 t2
    simp [r2, a, f, gain, sumX, sumY, plus] at h ⊢
    omega
  · have h := Int.add_neg s3 t3
    simp [r3, f, g, m, gain, sumX, sumY, plus] at h ⊢
    omega
  · have h := Int.add_neg s4 t4
    simp [r4, a, f, g, m, gain, sumX, sumY, plus] at h ⊢
    omega
  · have h := Int.add_neg s5 t5
    simp [r5, b, g, m, gain, sumX, sumY, plus] at h ⊢
    omega
  · have h := Int.add_neg s6 t6
    simp [r6, lopez, g, m, gain, sumX, sumY, plus] at h ⊢
    omega
  · have h := Int.add_neg s7 t7
    simp [r7, dropRow, a, b, g, m, gain, sumX, sumY, plus] at h ⊢
    omega

theorem sample_valid {s : Stats} (hs : Sample s) : s.Negative ∧ s.Basic := by
  induction hs with
  | one r hr => exact endpoints r hr
  | join _ _ ih jh =>
    refine ⟨sum_negative _ _ ih.1 jh.1, ?_⟩
    have h := ih.2
    have j := jh.2
    simp only [Basic, plus, m] at h j ⊢
    omega

/-- A symbolic monotonicity proof for the ten pair coordinates and
the large-trace deficit. No finite differences or floating point. -/
theorem below_negative {s t : Stats} (ht : t.Negative) (h : s.Below t) :
    s.Negative := by
  rcases ht with ⟨t0,t1,t2,t3,t4,t5,t6,t7⟩
  rcases h with ⟨hn,hx1,hx2,hx3,hx4,hx5,hkk,hmm,hy12,hy13,hy14,hy15,hy23,hy24,hy25,hy34,hy35,hy45,hholes⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [r0, hrow, outer, f, gain, sumX, sumY] at t0 ⊢
    omega
  · simp [r1, a, f, gain, sumX, sumY] at t1 ⊢
    omega
  · simp [r2, a, f, gain, sumX, sumY] at t2 ⊢
    omega
  · simp [r3, f, g, m, gain, sumX, sumY] at t3 ⊢
    omega
  · simp [r4, a, f, g, m, gain, sumX, sumY] at t4 ⊢
    omega
  · simp [r5, b, g, m, gain, sumX, sumY] at t5 ⊢
    omega
  · simp [r6, lopez, g, m, gain, sumX, sumY] at t6 ⊢
    omega
  · simp [r7, dropRow, a, b, g, m, gain, sumX, sumY] at t7 ⊢
    omega

theorem observed {s t : Stats} (ht : Sample t) (h : s.Below t) :
    s.Negative ∧ s.Basic := by
  obtain ⟨neg, basic⟩ := sample_valid ht
  refine ⟨below_negative neg h, ?_⟩
  simpa only [Basic, m, h.n, h.x1, h.x4] using basic


/-- The second factorial moment inequality, before choosing a percentage.
With N in {0,...,4}, k = sum N and kk = sum N(N-1), this is exactly
E[N(N-1)] ≤ 12 (p² + p(1-p)/10) where p = k/(4n). -/
def Moment (n k kk : Int) := 40*n*kk ≤ 12*n*k + 27*k*k

theorem spec_bound {n k kk u : Int} (hn : 0 < n) (hk : 0 ≤ k)
    (h : Moment n k kk) (cap : 25*k ≤ u*n) :
    215280000*kk - 645840*(100+9*u)*k ≤ 0 := by
  unfold Moment at h
  have hc := Int.mul_le_mul_of_nonneg_right cap hk
  have H : n * (1000*kk) ≤ n * ((300+27*u)*k) := by
    calc
      _ = 25 * (40*n*kk) := by grind
      _ ≤ 25 * (12*n*k + 27*k*k) := by omega
      _ = n * (300*k) + 27*(25*k*k) := by grind
      _ ≤ n * (300*k) + 27*(u*n*k) := by omega
      _ = _ := by grind
  have bound : 1000*kk ≤ (300+27*u)*k := Int.le_of_mul_le_mul_left H hn
  calc
    _ = 215280 * (1000*kk - (300+27*u)*k) := by grind
    _ ≤ 0 := by omega

/-- Only these three rank-seven inequalities enter the sixth (zero-based)
residual. They are hypotheses, with 902980 visible in lopez. -/
structure RankSeven (s : Stats) : Prop where
  l12 : lopez s.x5 s.y12 s.n ≤ 0
  l15 : lopez s.x4 s.y15 s.n ≤ 0
  l25 : lopez s.x4 s.y25 s.n ≤ 0

/-- The genuinely external inequalities needed after sampling. -/
structure Inputs (s : Stats) : Prop where
  specK : Moment s.n s.x4 s.kk
  specM : Moment s.n s.m s.mm
  holes : s.hrow ≤ 0
  t13 : s.x1 ≤ s.y13
  t35 : s.x3 ≤ s.y35
  rankSeven : 48*s.n ≤ 25*s.x4 → 25*s.m ≤ 32*s.n → s.RankSeven

/-- Case split on the actual two means. Covers the whole triangle,
including all boundary points. Only the low-M, high-K branch needs Lopez. -/
theorem combine {s : Stats} (neg : s.Negative) (base : s.Basic)
    (inputs : s.Inputs) : s.gain < 0 := by
  rcases neg with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  rcases base with ⟨hn,hk,hm,hx⟩
  have tri : s.x4 + s.m ≤ 4*s.n := by unfold m; omega
  have F : ∀ u : Int, 25*s.x4 ≤ u*s.n → s.f u ≤ 0 :=
    fun _ hu => spec_bound hn hk inputs.specK hu
  have G : ∀ u : Int, 25*s.m ≤ u*s.n → s.g u ≤ 0 :=
    fun _ hu => spec_bound hn hm inputs.specM hu
  by_cases k9 : 25*s.x4 ≤ 9*s.n
  · have hf := F 9 k9
    have hh := inputs.holes
    unfold r0 at h0
    omega
  by_cases k20 : 25*s.x4 ≤ 20*s.n
  · have hf := F 20 k20
    have ha : s.a 9 ≤ 0 := by simp [a]; omega
    unfold r1 at h1
    omega
  by_cases k30 : 25*s.x4 ≤ 30*s.n
  · have hf := F 30 k30
    have ha : s.a 20 ≤ 0 := by simp [a]; omega
    unfold r2 at h2
    omega
  by_cases k36 : 25*s.x4 ≤ 36*s.n
  · have hf := F 36 k36
    have hg := G 70 (by omega)
    unfold r3 at h3
    omega
  by_cases m40 : 40*s.n ≤ 25*s.m
  · have hb : s.b 40 ≤ 0 := by simp [b]; omega
    have hg := G 64 (by omega)
    unfold r5 at h5
    omega
  by_cases k48 : 25*s.x4 ≤ 48*s.n
  · have ha : 0 ≤ s.a 48 := by simp [a]; omega
    have hf := F 48 k48
    have hg := G 40 (by omega)
    unfold r4 at h4
    omega
  by_cases m32 : 25*s.m ≤ 32*s.n
  · have hg := G 32 m32
    rcases inputs.rankSeven (by omega) m32 with ⟨l12,l15,l25⟩
    unfold r6 at h6
    omega
  · have ha : s.a 48 ≤ 0 := by simp [a]; omega
    have hb : s.b 32 ≤ 0 := by simp [b]; omega
    have hg := G 52 (by omega)
    have t13 := inputs.t13
    have t35 := inputs.t35
    unfold r7 dropRow at h7
    omega

/-- The complete arithmetic certificate, for any nonempty finite sample
and any coordinatewise allowed pair totals and hole deficit. -/
theorem certificate {s t : Stats} (sample : Sample t) (real : s.Below t)
    (inputs : s.Inputs) : s.gain < 0 := by
  obtain ⟨neg, base⟩ := observed sample real
  exact combine neg base inputs

/-- The edge-count identity in slot totals. W = 53820 and
8031231 − 129 W = 1088451 counts all traces of size at least three. -/
def Accounting (s : Stats) (size : Nat) : Prop :=
  4000*s.n*((size : Int) - 8031231) =
  1184040000*s.sumX + 376740000*s.sumY - 129*215280000*s.n - 4000*s.holes

/-- Strict negativity plus integrality produces the extra one. -/
theorem deficit {s t : Stats} {size : Nat} (sample : Sample t) (real : s.Below t)
    (inputs : s.Inputs) (count : s.Accounting size) : size + 62001 ≤ 8031231 := by
  have h := certificate sample real inputs
  have hn := (observed sample real).2.1
  unfold Accounting at count
  unfold gain at h
  have ht : 4000*s.n*((size : Int)-8031231) + 4000*s.n*62000 < 0 := by omega
  rw [← Int.mul_add] at ht
  apply Classical.byContradiction
  intro hb
  have hh : 0 ≤ (size : Int)-8031231+62000 := by omega
  have hp := Int.mul_nonneg (show 0 ≤ 4000*s.n by omega) hh
  omega

end Stats
end EMC

#print axioms EMC.pattern_count
#print axioms EMC.finite_check
#print axioms EMC.endpoints
#print axioms EMC.Stats.below_negative
#print axioms EMC.Stats.combine
#print axioms EMC.Stats.certificate
#print axioms EMC.Stats.deficit


/-! ## Maxima.lean -/

namespace EMC
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

/-- Sharp upper bounds, each in units of 1/215280000000. -/
abbrev Sharp (s : Stats) : Prop :=
  s.r0 ≤ -3172718560 ∧
  s.r1 ≤ -15502720000 ∧
  s.r2 ≤ -20669440000 ∧
  s.r3 ≤ -143999046400 ∧
  s.r4 ≤ -179856083200 ∧
  s.r5 ≤ -37057414720 ∧
  s.r6 ≤ -29555720000 ∧
  s.r7 ≤ -24733926400

theorem exact_upper (r : Ranks) (hr : Allowed r) : Sharp (top r) := by
  have hall : patterns.all (fun a => decide (Sharp (top a))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall r ((mem_patterns r).mpr hr))

theorem attained :
    (Allowed ⟨0,0,5,5⟩ ∧ (top ⟨0,0,5,5⟩).r0 = -3172718560) ∧
    (Allowed ⟨3,3,3,3⟩ ∧ (top ⟨3,3,3,3⟩).r1 = -15502720000) ∧
    (Allowed ⟨3,3,3,3⟩ ∧ (top ⟨3,3,3,3⟩).r2 = -20669440000) ∧
    (Allowed ⟨3,3,3,3⟩ ∧ (top ⟨3,3,3,3⟩).r3 = -143999046400) ∧
    (Allowed ⟨3,3,3,3⟩ ∧ (top ⟨3,3,3,3⟩).r4 = -179856083200) ∧
    (Allowed ⟨0,3,5,5⟩ ∧ (top ⟨0,3,5,5⟩).r5 = -37057414720) ∧
    (Allowed ⟨0,5,5,5⟩ ∧ (top ⟨0,5,5,5⟩).r6 = -29555720000) ∧
    (Allowed ⟨3,3,3,3⟩ ∧ (top ⟨3,3,3,3⟩).r7 = -24733926400) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> unfold Allowed <;> decide +kernel
end EMC

#print axioms EMC.exact_upper
#print axioms EMC.attained


/-! ## Star.lean -/

/-! A family is a Boolean predicate evaluated on the canonical increasing
lists of eight different points of Fin 33. Values outside this domain
never enter membership, the matching condition, or extensional equality. -/

namespace EMC
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- All subsequences of length k, in the order induced by xs. -/
def picks {α : Type} : List α → Nat → List (List α)
  | [], 0 => [[]]
  | [], _+1 => []
  | _::_, 0 => [[]]
  | x::xs, k+1 => picks xs (k+1) ++ (picks xs k).map (x :: ·)

/-- Pascal recurrence. -/
def binom : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => binom n (k+1) + binom n k

theorem picks_length {α : Type} (xs : List α) (k : Nat) :
    (picks xs k).length = binom xs.length k := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih => cases k <;> simp [picks, binom, ih]

theorem picks_zero {α : Type} (xs : List α) : picks xs 0 = [[]] := by
  cases xs <;> rfl

/-- The selected edges really are precisely the length-k sublists. -/
theorem mem_picks {α : Type} (e xs : List α) (k : Nat) :
    e ∈ picks xs k ↔ e.Sublist xs ∧ e.length = k := by
  induction xs generalizing k e with
  | nil => cases k <;> cases e <;> simp [picks]
  | cons x xs ih =>
    cases k with
    | zero => cases e <;> simp [picks]
    | succ k =>
      simp only [picks, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨he,hk⟩ | ⟨l,⟨hl,hlen⟩,rfl⟩)
        · exact ⟨.cons x he,hk⟩
        · exact ⟨.cons_cons x hl,by simp [hlen]⟩
      · rintro ⟨hs,he⟩
        cases hs with
        | cons _ h => exact Or.inl ⟨h,he⟩
        | cons_cons _ h => exact Or.inr ⟨_,⟨h,by simpa using he⟩,rfl⟩

theorem picks_nodup {α : Type} {xs : List α} (hx : xs.Nodup) (k : Nat) :
    (picks xs k).Nodup := by
  induction xs generalizing k with
  | nil => cases k <;> simp [picks]
  | cons x xs ih =>
    obtain ⟨hnot,hn⟩ := List.nodup_cons.mp hx
    cases k with
    | zero => simp [picks]
    | succ k =>
      rw [picks, List.nodup_append]
      refine ⟨ih hn _, ?_, ?_⟩
      · exact List.Pairwise.map (x :: ·) (fun _ _ h eq => h (List.cons.inj eq).2) (ih hn k)
      · intro e he e2 hm eq
        subst e2
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp hm
        exact hnot (((mem_picks _ _ _).mp he).1.subset (by simp))

def avoids {α : Type} (T : α → Bool) (e : List α) : Bool :=
  e.all (fun x => !(T x))

theorem avoid_cons {α : Type} (T : α → Bool) (x : α) (xs : List (List α)) :
    (xs.map (x :: ·)).filter (avoids T) =
      if T x then [] else (xs.filter (avoids T)).map (x :: ·) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.filter_cons, ih, List.filter_cons]
    cases h : T x <;> cases ha : avoids T a <;>
      simp [avoids] at ha ⊢ <;> simp [h, ha] <;> assumption

/-- Avoiding a mask is equivalent to choosing solely from its complement. -/
theorem filter_picks {α : Type} (T : α → Bool) (xs : List α) (k : Nat) :
    (picks xs k).filter (avoids T) = picks (xs.filter fun x => !(T x)) k := by
  induction xs generalizing k with
  | nil => cases k <;> simp [picks, avoids]
  | cons x xs ih =>
    cases k with
    | zero => simp [picks_zero, avoids]
    | succ k =>
      rw [picks, List.filter_append, ih, avoid_cons, ih, List.filter_cons]
      cases T x <;> simp [picks]

theorem complementary {α : Type} (xs : List α) (P : α → Bool) :
    (xs.filter P).length + (xs.filter fun x => !(P x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons]
    cases P x <;> simp <;> omega

/-- Containment gives a cardinal bound, with equality precisely on
agreement throughout the enumerating list. -/
theorem compare_filters {α : Type} (xs : List α) (P Q : α → Bool)
    (sub : ∀ x ∈ xs, P x = true → Q x = true) :
    (xs.filter P).length ≤ (xs.filter Q).length ∧
    ((xs.filter P).length = (xs.filter Q).length ↔ ∀ x ∈ xs, P x = Q x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := sub x (by simp)
    obtain ⟨le,eq⟩ := ih (fun y hy => sub y (by simp [hy]))
    rw [List.filter_cons, List.filter_cons, List.forall_mem_cons]
    cases hp : P x <;> cases hq : Q x <;> simp [hp,hq,← eq] at head ⊢ <;> omega

abbrev Point := Fin 33
abbrev Edge := List Point
abbrev Mask := Point → Bool
abbrev Family := Edge → Bool

def points : List Point := List.finRange 33
def allEdges := picks points 8
def maskSize (T : Mask) := (points.filter T).length
def card (F : Family) := (allEdges.filter F).length
def Star (T : Mask) : Family := fun e => !(avoids T e)
def Covers (F : Family) (T : Mask) : Prop :=
  ∀ e ∈ allEdges, F e = true → Star T e = true
def Covered (F : Family) : Prop := ∃ T : Mask, maskSize T = 3 ∧ Covers F T
def FullStar (F : Family) : Prop :=
  ∃ T : Mask, maskSize T = 3 ∧ ∀ e ∈ allEdges, F e = Star T e
def misses (F : Family) (T : Mask) :=
  card (fun e => F e && avoids T e)
def Near (F : Family) : Prop := ∃ T : Mask, maskSize T = 5 ∧ misses F T ≤ 62000
def DisjointEdges (a b : Edge) : Prop := ∀ x ∈ a, x ∉ b
def Member (F : Family) (a : Edge) : Prop := a ∈ allEdges ∧ F a = true
def NoFour (F : Family) : Prop :=
  ∀ a b c d, Member F a → Member F b → Member F c → Member F d →
    DisjointEdges a b → DisjointEdges a c → DisjointEdges a d →
    DisjointEdges b c → DisjointEdges b d → DisjointEdges c d → False

/-- The exact target of the near-cover argument, with no external assumptions. -/
def NearCover33 : Prop :=
  ∀ F : Family, NoFour F → Near F →
    card F ≤ 8031231 ∧ (card F = 8031231 ↔ FullStar F)

theorem points_length : points.length = 33 := by simp [points]
theorem allEdges_nodup : allEdges.Nodup := by
  apply picks_nodup
  decide +kernel

theorem numerical : binom 33 8 = 13884156 ∧ binom 30 8 = 5852925 ∧
    binom 28 7 = 1184040 ∧ binom 28 6 = 376740 ∧
    binom 22 7 = 170544 ∧ binom 22 7 + binom 21 6 = 224808 ∧
    binom 29 7 - binom 26 7 = 902980 ∧
    binom 5 3 * binom 28 5 + binom 5 4 * binom 28 4 + binom 28 3 = 1088451 := by
  decide +kernel

/-- Every full triple star has exactly the claimed cardinality. -/
theorem star_card (T : Mask) (ht : maskSize T = 3) : card (Star T) = 8031231 := by
  have hc := complementary points T
  rw [points_length] at hc
  unfold maskSize at ht
  have h30 : (points.filter fun x => !(T x)).length = 30 := by omega
  have h := complementary allEdges (avoids T)
  change (allEdges.filter (avoids T)).length + card (Star T) = allEdges.length at h
  have havoid : (allEdges.filter (avoids T)).length = binom 30 8 := by
    rw [allEdges, filter_picks, picks_length, h30]
  have hsize : allEdges.length = binom 33 8 := by rw [allEdges, picks_length, points_length]
  rw [havoid, hsize, numerical.1, numerical.2.1] at h
  omega

theorem full_card {F : Family} (hf : FullStar F) : card F = 8031231 := by
  obtain ⟨T,ht,eq⟩ := hf
  have sub : Covers F T := fun e he h => (eq e he).symm.trans h
  exact ((compare_filters allEdges F (Star T) sub).2.mpr eq).trans (star_card T ht)

/-- This entire branch needs neither a matching nor a near-cover hypothesis. -/
theorem covered_case {F : Family} (h : Covered F) :
    card F ≤ 8031231 ∧ (card F = 8031231 ↔ FullStar F) := by
  obtain ⟨T,ht,sub⟩ := h
  obtain ⟨le,eq⟩ := compare_filters allEdges F (Star T) sub
  change card F ≤ card (Star T) at le
  change card F = card (Star T) ↔ _ at eq
  rw [star_card T ht] at le eq
  exact ⟨le, fun h => ⟨T,ht,eq.mp h⟩, full_card⟩

end EMC

#print axioms EMC.mem_picks
#print axioms EMC.allEdges_nodup
#print axioms EMC.numerical
#print axioms EMC.star_card
#print axioms EMC.covered_case


/-! ## Transfer.lean -/

namespace EMC
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- Labels 1,...,k are represented by 0,...,k-1. -/
def first (k : Nat) : Mask := fun x => decide (x.val < k)

def Earlier : Edge → Edge → Prop
  | [], [] => True
  | x::xs, y::ys => x.val ≤ y.val ∧ Earlier xs ys
  | _, _ => False

def Shifted (G : Family) : Prop :=
  ∀ a b, a ∈ allEdges → Member G b → Earlier a b → G a = true

def cut (G : Family) : Family := fun e => G e && Star (first 5) e
def missing (G : Family) := card (fun e => Star (first 3) e && !(G e))
def earlyA : Edge := [3,4,5,6,7,8,9,10]
def earlyB : Edge := [3,4,5,6,7,8,9,11]

theorem early_facts :
    earlyA ∈ allEdges ∧ earlyB ∈ allEdges ∧ earlyA ≠ earlyB ∧
    avoids (first 3) earlyA = true ∧ avoids (first 3) earlyB = true ∧
    Star (first 5) earlyA = true ∧ Star (first 5) earlyB = true := by
  rw [allEdges, mem_picks, mem_picks]
  decide +kernel

def Rising : Edge → Prop
  | x::y::xs => x.val < y.val ∧ Rising (y::xs)
  | _ => True

theorem rising_of_pairwise {e : Edge}
    (h : e.Pairwise (fun a b => a.val < b.val)) : Rising e := by
  induction e with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      obtain ⟨hl,ht⟩ := List.pairwise_cons.mp h
      exact ⟨hl y (by simp), ih ht⟩

/-- The two lexicographically earliest exterior edges are also the
first two in the componentwise order relevant to shifting. -/
theorem first_two (e : Edge) (he : e ∈ allEdges) (ha : avoids (first 3) e = true) :
    Earlier earlyA e ∧ (e ≠ earlyA → Earlier earlyB e) := by
  obtain ⟨sub, len⟩ := (mem_picks e points 8).mp he
  have hs : points.Pairwise (fun x y => x.val < y.val) := by decide +kernel
  have hr := rising_of_pairwise (hs.sublist sub)
  rcases e with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨f,_ | ⟨g,_ | ⟨j,_ | ⟨k,_ | tail⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at len
  have low : 3 ≤ a.val := by
    have h := List.all_eq_true.mp ha a (by simp)
    simpa [first] using h
  simp only [Rising] at hr
  simp [Earlier, earlyA, earlyB, Fin.ext_iff]
  omega

theorem large_list {α : Type} {xs : List α} (hn : xs.Nodup) (hl : 2 ≤ xs.length)
    (a : α) : ∃ e ∈ xs, e ≠ a := by
  cases xs with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      by_cases h : x = a
      · subst x
        exact ⟨y,by simp,fun eq => (List.nodup_cons.mp hn).1 (by simp [eq])⟩
      · exact ⟨x,by simp,h⟩

theorem length_two {α : Type} {xs : List α} {a b : α} (ha : a ∈ xs)
    (hb : b ∈ xs) (hne : a ≠ b) : 2 ≤ xs.length := by
  cases xs with
  | nil => simp at ha
  | cons x xs =>
    cases xs with
    | nil =>
      simp at ha hb
      exact False.elim (hne (ha.trans hb.symm))
    | cons => simp

/-- Deletion cannot collapse the two-exterior case. -/
theorem survive {G : Family} (shift : Shifted G) (two : 2 ≤ misses G (first 3)) :
    2 ≤ misses (cut G) (first 3) := by
  let ext := fun e => G e && avoids (first 3) e
  have hn : (allEdges.filter ext).Nodup := allEdges_nodup.filter _
  obtain ⟨e,he,hne⟩ := large_list hn two earlyA
  obtain ⟨hu,hg⟩ := List.mem_filter.mp he
  obtain ⟨gm,ha⟩ := Bool.and_eq_true _ _ |>.mp hg
  obtain ⟨ea,eb⟩ := first_two e hu ha
  obtain ⟨ua,ub,ne,aa,ab,fa,fb⟩ := early_facts
  have ga := shift earlyA e ua ⟨hu,gm⟩ ea
  have gb := shift earlyB e ub ⟨hu,gm⟩ (eb hne)
  apply length_two (a := earlyA) (b := earlyB) _ _ ne
  · exact List.mem_filter.mpr ⟨ua,by simp [cut,ga,fa,aa]⟩
  · exact List.mem_filter.mpr ⟨ub,by simp [cut,gb,fb,ab]⟩

theorem earlier_hit {a b : Edge} (hab : Earlier a b) {k : Nat}
    (h : Star (first k) b = true) : Star (first k) a = true := by
  induction a generalizing b with
  | nil =>
    cases b <;> simp [Star, avoids, Earlier] at *
  | cons x xs ih =>
    cases b with
    | nil => simp [Earlier] at hab
    | cons y ys =>
      obtain ⟨xy,ht⟩ := hab
      by_cases hy : y.val < k
      · have hx : x.val < k := by omega
        simp [Star, avoids, first, hx]
      · have tail : Star (first k) ys = true := by
          simpa [Star, avoids, first, hy] using h
        have hxs := ih ht tail
        simp [Star, avoids] at hxs ⊢
        simp [hxs]

theorem cut_shifted {G : Family} (h : Shifted G) : Shifted (cut G) := by
  intro a b ua mb hab
  obtain ⟨ub,hb⟩ := mb
  obtain ⟨gb,fb⟩ := Bool.and_eq_true _ _ |>.mp hb
  exact Bool.and_eq_true _ _ |>.mpr ⟨h a b ua ⟨ub,gb⟩ hab, earlier_hit hab fb⟩

theorem cut_noFour {G : Family} (h : NoFour G) : NoFour (cut G) := by
  have sub : ∀ a, Member (cut G) a → Member G a :=
    fun _ m => ⟨m.1, ((Bool.and_eq_true _ _).mp m.2).1⟩
  intro a b c d ma mb mc md
  exact h a b c d (sub a ma) (sub b mb) (sub c mc) (sub d md)

theorem cut_cover (G : Family) : Covers (cut G) (first 5) :=
  fun _ _ h => ((Bool.and_eq_true _ _).mp h).2

theorem split_card (F Q : Family) :
    card F = card (fun e => F e && Q e) + card (fun e => F e && !(Q e)) := by
  unfold card
  generalize allEdges = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    cases F x <;> cases Q x <;> simp <;> omega

theorem cut_card (G : Family) : card G = card (cut G) + misses G (first 5) := by
  unfold cut misses
  simpa only [Star, Bool.not_not] using split_card G (Star (first 5))

/-- The three-star accounting identity for any family. -/
theorem missing_identity (G : Family) :
    card G + missing G = 8031231 + misses G (first 3) := by
  have h := split_card G (Star (first 3))
  have j := split_card (Star (first 3)) G
  rw [star_card _ (by decide +kernel)] at j
  have comm : (fun e => Star (first 3) e && G e) = (fun e => G e && Star (first 3) e) :=
    funext fun _ => Bool.and_comm _ _
  rw [comm] at j
  unfold missing misses
  simp only [Star, Bool.not_not] at h j ⊢
  omega

end EMC

#print axioms EMC.first_two
#print axioms EMC.survive
#print axioms EMC.cut_shifted
#print axioms EMC.cut_card
#print axioms EMC.missing_identity


/-! ## Attainment.lean -/

namespace EMC
set_option maxHeartbeats 1500000

theorem hit_point {T : Mask} {a : Edge} (h : Star T a = true) :
    ∃ x ∈ a, T x = true := by
  apply Classical.byContradiction
  intro hn
  have ha : avoids T a = true := by
    apply List.all_eq_true.mpr
    intro x hx
    have hh : T x ≠ true := fun h => hn ⟨x,hx,h⟩
    simp [hh]
  simp [Star,ha] at h

theorem different {a b : Edge} {x y : Point} (h : DisjointEdges a b)
    (hx : x ∈ a) (hy : y ∈ b) : x.val ≠ y.val := by
  intro he
  have eq := Fin.ext he
  subst y
  exact h x hx hy

/-- A concrete full star witnesses sharpness, independently of the bridges. -/
theorem sharp_example : NoFour (Star (first 3)) ∧ Near (Star (first 3)) ∧
    card (Star (first 3)) = 8031231 ∧ FullStar (Star (first 3)) := by
  have size : maskSize (first 3) = 3 := by decide +kernel
  refine ⟨?_,?_,star_card _ size,⟨first 3,size,fun _ _ => rfl⟩⟩
  · intro a b c d ma mb mc md ab ac ad bc bd cd
    obtain ⟨x,hx,lx⟩ := hit_point ma.2
    obtain ⟨y,hy,ly⟩ := hit_point mb.2
    obtain ⟨z,hz,lz⟩ := hit_point mc.2
    obtain ⟨w,hw,lw⟩ := hit_point md.2
    have xy := different ab hx hy
    have xz := different ac hx hz
    have xw := different ad hx hw
    have yz := different bc hy hz
    have yw := different bd hy hw
    have zw := different cd hz hw
    simp [first] at lx ly lz lw
    omega
  · refine ⟨first 5,by decide +kernel,?_⟩
    have none : (fun a => Star (first 3) a && avoids (first 5) a) = (fun _ => false) := by
      funext a
      cases h : Star (first 3) a with
      | false => rfl
      | true =>
        obtain ⟨x,hx,lx⟩ := hit_point h
        have hn : avoids (first 5) a ≠ true := by
          intro ha
          have big := List.all_eq_true.mp ha x hx
          simp [first] at lx big
          omega
        simp [hn]
    unfold misses card
    rw [none, List.filter_eq_nil_iff.mpr (by simp)]
    simp

end EMC

#print axioms EMC.sharp_example


/-! ## Sampling.lean -/

namespace EMC
namespace Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def total {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x::xs, f => f x + total xs f

variable {α β : Type}

theorem const (xs : List α) (c : Nat) : total xs (fun _ => c) = xs.length*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.succ_mul, Nat.add_comm]

theorem add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total, total, total, ih]; omega

theorem mul (xs : List α) (k : Nat) (f : α → Nat) :
    total xs (fun x => k*f x) = k*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => rw [total, total, ih, Nat.mul_add]

theorem mono (xs : List α) {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [total, total]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem congr (xs : List α) {f g : α → Nat} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (mono xs fun x hx => Nat.le_of_eq (h x hx)) (mono xs fun x hx => Nat.le_of_eq (h x hx).symm)

theorem interchange (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total, const]
  | cons x xs ih =>
    rw [total, ih]
    simp only [total, add]

theorem restricted (xs : List α) (p : α → Bool) (f : α → Nat) :
    total (xs.filter p) f = total xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [total,h,ih]

theorem count (xs : List α) (p : α → Bool) :
    total xs (fun x => if p x then 1 else 0) = (xs.filter p).length := by
  rw [← restricted xs p (fun _ => 1), const, Nat.mul_one]

theorem image_eq {xs : Edge} (nd : xs.Nodup) {e : Edge} (he : e.Sublist xs)
    (p : Mask) (hp : ∀ x ∈ xs, p x = true ↔ x ∈ e) : xs.filter p = e := by
  have sub : e.Sublist (xs.filter p) := by
    exact List.sublist_filter_iff.mpr ⟨e,he,(List.filter_eq_self.mpr
      (fun x hx => (hp x (he.subset hx)).mpr hx)).symm⟩
  apply Eq.symm
  apply sub.eq_of_length_le
  apply (List.Nodup.sublist List.filter_sublist nd).length_le_of_subset
  intro x hx
  obtain ⟨mem,h⟩ := List.mem_filter.mp hx
  exact (hp x mem).mp h

def inside (a : Edge) : Mask := fun x => decide (x ∈ a)
def rest (xs a : Edge) := xs.filter fun x => !(inside a x)
def disj (a b : Edge) := avoids (inside a) b

theorem rest_length {xs a : Edge} (nd : xs.Nodup) (ha : a.Sublist xs) :
    a.length + (rest xs a).length = xs.length := by
  have h := complementary xs (inside a)
  rw [image_eq nd ha (inside a) (by simp [inside])] at h
  exact h

theorem disj_spec (a b : Edge) : disj a b = true ↔ DisjointEdges a b := by
  simp only [disj, avoids, List.all_eq_true, inside, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun h x hx hy => h x hy hx, fun h x hx hy => h x hy hx⟩

theorem symm (a b : Edge) : disj a b = disj b a := by
  apply Bool.eq_iff_iff.mpr
  rw [disj_spec,disj_spec]
  exact ⟨fun h x hx hy => h x hy hx, fun h x hx hy => h x hy hx⟩

theorem neighbours (xs a : Edge) (k : Nat) :
    (picks xs k).filter (disj a) = picks (rest xs a) k := filter_picks (inside a) xs k

theorem neighbour_mem {xs a b : Edge} {k : Nat} :
    b ∈ picks (rest xs a) k ↔ b ∈ picks xs k ∧ DisjointEdges a b := by
  rw [← neighbours, List.mem_filter, disj_spec]

/-- Every k-set has the same number of disjoint k-sets. -/
theorem degree {xs a : Edge} {k : Nat} (nd : xs.Nodup) (ha : a ∈ picks xs k) :
    (picks (rest xs a) k).length = binom (xs.length-k) k := by
  obtain ⟨sub, len⟩ := (mem_picks _ _ _).mp ha
  have hl := rest_length nd sub
  rw [picks_length,show (rest xs a).length = xs.length-k by omega]

/-- Sum over ordered disjoint pairs, then reverse the order of summation. -/
theorem regular {xs : Edge} (nd : xs.Nodup) (k : Nat) (f : Edge → Nat) :
    total (picks xs k) (fun a => total (picks (rest xs a) k) f) =
    binom (xs.length-k) k * total (picks xs k) f := by
  simp only [← neighbours, restricted]
  rw [interchange (picks xs k) (picks xs k) (fun a b => if disj a b then f b else 0), ← mul]
  apply congr
  intro b hb
  calc
    _ = total (picks xs k) (fun a => if disj b a then f b else 0) := by
      apply congr
      intro a _
      rw [symm a b]
    _ = _ := by
      rw [← restricted _ _ (fun _ => f b), neighbours, const, degree nd hb]

theorem two_draws {xs : Edge} (nd : xs.Nodup) (k : Nat)
    (pos : 0 < binom (xs.length-k) k) (f g : Edge → Nat) (c L : Nat)
    (h : ∀ a ∈ picks xs k, ∀ b ∈ picks xs k, DisjointEdges a b → L ≤ c + f a + g b) :
    (picks xs k).length*L ≤ (picks xs k).length*c + total (picks xs k) f + total (picks xs k) g := by
  let d := binom (xs.length-k) k
  have per : ∀ a ∈ picks xs k, d*L ≤ d*(c + f a) + total (picks (rest xs a) k) g := by
    intro a ha
    have hh := mono (picks (rest xs a) k) (f := fun _ => L) (g := fun b => c + f a + g b)
      (fun b hb => h a ha b (neighbour_mem.mp hb).1 (neighbour_mem.mp hb).2)
    rw [const, add, const, degree nd ha] at hh
    exact hh
  have agg := mono (picks xs k) (f := fun _ => d*L)
    (g := fun a => d*(c+f a) + total (picks (rest xs a) k) g) per
  rw [const, add, mul, add, const, regular nd] at agg
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (binom _ _) _, Nat.mul_assoc]
  exact agg

/-- Uniform three-slot marginal bound, proved just by double counting. -/
theorem three_draws {xs : Edge} (nd : xs.Nodup) (k : Nat)
    (pos : 0 < binom (xs.length-k) k) (pos' : 0 < binom (xs.length-k-k) k)
    (f g h : Edge → Nat) (L : Nat)
    (bound : ∀ a ∈ picks xs k, ∀ b ∈ picks xs k, ∀ c ∈ picks xs k,
      DisjointEdges a b → DisjointEdges a c → DisjointEdges b c → L ≤ f a + g b + h c) :
    (picks xs k).length*L ≤ total (picks xs k) f + total (picks xs k) g + total (picks xs k) h := by
  let d := binom (xs.length-k) k
  have per : ∀ a ∈ picks xs k, d*L ≤ d*f a + total (picks (rest xs a) k) g +
      total (picks (rest xs a) k) h := by
    intro a ha
    have hd := degree nd ha
    have hn : (rest xs a).Nodup := List.Nodup.sublist List.filter_sublist nd
    have hl := rest_length nd ((mem_picks _ _ _).mp ha).1
    have len := ((mem_picks _ _ _).mp ha).2
    have hp : 0 < binom ((rest xs a).length-k) k := by
      rw [show (rest xs a).length = xs.length-k by omega]
      exact pos'
    have hh := two_draws hn k hp g h (f a) L (by
      intro b hb c hc bc
      obtain ⟨ub,ab⟩ := neighbour_mem.mp hb
      obtain ⟨uc,ac⟩ := neighbour_mem.mp hc
      exact bound a ha b ub c uc ab ac bc)
    rw [hd] at hh
    exact hh
  have agg := mono (picks xs k) (f := fun _ => d*L)
    (g := fun a => d*f a + total (picks (rest xs a) k) g + total (picks (rest xs a) k) h) per
  rw [const, add, add, mul, regular nd, regular nd] at agg
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (binom _ _) _, Nat.mul_assoc]
  exact agg

end Sampling
end EMC
#print axioms EMC.Sampling.three_draws


/-! ## Nested.lean -/

namespace EMC.Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem perm_total {α : Type} {xs ys : List α} (perm : xs.Perm ys) (f : α → Nat) :
    total xs f = total ys f := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [total,total,ih]
  | swap => simp only [total]; omega
  | trans _ _ ih jh => exact ih.trans jh

def under (b a : Edge) : Bool := decide (b.Sublist a)

theorem sub_picks {xs a : Edge} (nd : xs.Nodup) (ha : a.Sublist xs)
    (k : Nat) (f : Edge → Nat) :
    total (picks a k) f =
      total (picks xs k) (fun b => if under b a then f b else 0) := by
  rw [← restricted (picks xs k) (fun b => under b a) f]
  apply perm_total
  apply (List.perm_ext_iff_of_nodup (picks_nodup (nd.sublist ha) _)
    ((picks_nodup nd _).sublist List.filter_sublist)).mpr
  intro b
  rw [List.mem_filter, mem_picks, mem_picks, under, decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.1.trans ha,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

def insertAtOrder (xs b : Edge) (x : Point) : Edge :=
  xs.filter fun y => decide (y = x ∨ y ∈ b)

/-- A fixed k-set is contained in at most n-k different (k+1)-sets:
the one additional point reconstructs the sorted superset. -/
theorem extensions {xs b : Edge} {k : Nat} (nd : xs.Nodup) (hb : b ∈ picks xs k) :
    ((picks xs (k+1)).filter (under b)).length ≤ xs.length-k := by
  obtain ⟨bs,bl⟩ := (mem_picks _ _ _).mp hb
  have len := rest_length nd bs
  have upper : ((rest xs b).map (insertAtOrder xs b)).length = xs.length-k := by
    rw [List.length_map]; omega
  rw [← upper]
  apply ((picks_nodup nd _).sublist List.filter_sublist).length_le_of_subset
  intro a ha
  obtain ⟨ua,ba⟩ := List.mem_filter.mp ha
  obtain ⟨asub,al⟩ := (mem_picks _ _ _).mp ua
  have sub : b.Sublist a := of_decide_eq_true ba
  have hl := rest_length (nd.sublist asub) sub
  have hl1 : (rest a b).length = 1 := by omega
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp hl1
  have hx' : x ∈ rest a b := by rw [hx]; simp
  obtain ⟨xa,xb⟩ := List.mem_filter.mp hx'
  refine List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨asub.subset xa,xb⟩,?_⟩
  apply image_eq nd asub
  intro y _
  rw [decide_eq_true_eq]
  constructor
  · rintro (rfl | h)
    · exact xa
    · exact sub.subset h
  · intro ya
    by_cases h : y ∈ b
    · exact Or.inr h
    · have ym : y ∈ rest a b := List.mem_filter.mpr ⟨ya, by simp [inside,h]⟩
      rw [hx] at ym
      exact Or.inl (List.mem_singleton.mp ym)

/-- Downward incidence bound, with multiplicity at most n-k. -/
theorem shadow {xs : Edge} (nd : xs.Nodup) (k : Nat) (f : Edge → Nat) :
    total (picks xs (k+1)) (fun a => total (picks a k) f) ≤
    (xs.length-k)*total (picks xs k) f := by
  have heq : total (picks xs (k+1)) (fun a => total (picks a k) f) =
      total (picks xs (k+1)) (fun a => total (picks xs k)
        (fun b => if under b a then f b else 0)) := by
    apply congr
    intro a ha
    exact sub_picks nd ((mem_picks _ _ _).mp ha).1 k f
  rw [heq, interchange _ _ (fun a b => if under b a then f b else 0), ← mul]
  apply mono
  intro b hb
  rw [← restricted _ (under b) (fun _ => f b), const]
  exact Nat.mul_le_mul_right _ (extensions nd hb)

end EMC.Sampling
#print axioms EMC.Sampling.shadow


/-! ## Witness.lean -/

namespace EMC
namespace Witness
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev C := Fin 3
def pt (i : C) : Point := ⟨i.val,by omega⟩
def free21 : Edge := [12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32]
def free22 : Edge := 11 :: free21
def free23 : Edge := 10 :: free22

def loss (G : Family) (i : C) (a : Edge) : Nat := if G (pt i :: a) then 0 else 1
def charge (G : Family) (i : C) := total (picks free23 7) (loss G i)

theorem sub_free {a xs : Edge} {k : Nat} (ha : a ∈ picks xs k) : a.Sublist xs :=
  ((mem_picks _ _ _).mp ha).1

theorem length_free {a xs : Edge} {k : Nat} (ha : a ∈ picks xs k) : a.length = k :=
  ((mem_picks _ _ _).mp ha).2

theorem in23 {a xs : Edge} (ha : a ∈ picks xs 7) (hx : xs.Sublist free23) :
    a ∈ picks free23 7 :=
  (mem_picks _ _ _).mpr ⟨(sub_free ha).trans hx,length_free ha⟩

theorem centre_sub (i : C) : (pt i :: free23).Sublist points := by
  have h : ∀ j : Fin 3, (pt j :: free23).Sublist points := by decide +kernel
  exact h i

theorem valid (i : C) {a : Edge} (ha : a ∈ picks free23 7) :
    pt i :: a ∈ allEdges := by
  apply (mem_picks _ points 8).mpr
  exact ⟨((sub_free ha).cons_cons (pt i)).trans (centre_sub i),by simp [length_free ha]⟩

def row (G : Family) (i : C) : List Edge :=
  ((picks free23 7).filter fun a => !(G (pt i::a))).map (pt i :: ·)

theorem row_length (G : Family) (i : C) : (row G i).length = charge G i := by
  unfold row charge
  rw [List.length_map, ← count]
  apply Sampling.congr
  intro a _
  unfold loss
  cases G (pt i::a) <;> rfl

theorem row_nd (G : Family) (i : C) : (row G i).Nodup := by
  have hn := picks_nodup (show free23.Nodup by decide +kernel) 7
  exact List.Pairwise.map (pt i :: ·) (fun _ _ h eq => h (List.cons.inj eq).2)
    (List.Pairwise.filter _ hn)

theorem rows_apart (G : Family) {i j : C} (h : i ≠ j) :
    ∀ a ∈ row G i, ∀ b ∈ row G j, a ≠ b := by
  intro a ha b hb eq
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hb
  exact h (Fin.ext (congrArg (fun x : Point => x.val) (List.cons.inj eq).1))

theorem row_subset (G : Family) (i : C) :
    row G i ⊆ allEdges.filter (fun a => Star (first 3) a && !(G a)) := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hu,hg⟩ := List.mem_filter.mp he
  apply List.mem_filter.mpr
  refine ⟨valid i hu,?_⟩
  have hi : first 3 (pt i) = true := decide_eq_true i.isLt
  simp [Star, avoids, hi, hg]

/-- Holes from distinct centres have distinct first points. -/
theorem charges (G : Family) : charge G 0 + charge G 1 + charge G 2 ≤ missing G := by
  have nd : (row G 0 ++ row G 1 ++ row G 2).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr
      ⟨row_nd _ _,row_nd _ _,rows_apart _ (by decide)⟩,row_nd _ _,?_⟩
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact rows_apart G (i:=0) (j:=2) (by decide) a h
    · exact rows_apart G (i:=1) (j:=2) (by decide) a h
  have hh := nd.length_le_of_subset (List.append_subset.mpr
    ⟨List.append_subset.mpr ⟨row_subset G 0,row_subset G 1⟩,row_subset G 2⟩)
  rw [List.length_append,List.length_append,row_length,row_length,row_length] at hh
  exact hh

theorem total_append {α : Type} (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append,total,ih,Nat.add_assoc]

theorem total_map {α β : Type} (xs : List α) (f : α → β) (g : β → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,total,ih]

theorem charge22 (G : Family) (i : C) :
    total (picks free22 7) (loss G i) ≤ charge G i := by
  unfold charge free23
  rw [picks,total_append]
  simp only [Nat.reduceAdd]
  omega

theorem charge21 (G : Family) (i : C) :
    total (picks free21 7) (loss G i) +
    total (picks free21 6) (fun b => loss G i (10::b)) +
    total (picks free21 6) (fun b => loss G i (11::b)) ≤ charge G i := by
  unfold charge free23 free22
  rw [picks,picks,picks,total_append,total_append,total_map,total_map,total_append]
  simp only [Nat.reduceAdd]
  omega

theorem symD {a b : Edge} (h : DisjointEdges a b) : DisjointEdges b a :=
  fun x hx hy => h x hy hx

theorem separate {i j : C} {a b : Edge} (diff : i ≠ j)
    (ha : a ∈ picks free23 7) (hb : b ∈ picks free23 7) (h : DisjointEdges a b) :
    DisjointEdges (pt i :: a) (pt j :: b) := by
  have outside : ∀ i : Fin 3, pt i ∉ free23 := by decide +kernel
  intro x hx hy
  rcases List.mem_cons.mp hx with rfl | xa <;> rcases List.mem_cons.mp hy with eq | xb
  · exact diff (Fin.ext (congrArg (fun z : Point => z.val) eq))
  · exact outside i ((sub_free hb).subset xb)
  · subst x
    exact outside j ((sub_free ha).subset xa)
  · exact h x xa xb

theorem avoid_centre {E a : Edge} (he : avoids (first 3) E = true)
    (i : C) (h : DisjointEdges E a) : DisjointEdges E (pt i :: a) := by
  intro x hx hx'
  rcases List.mem_cons.mp hx' with rfl | ha
  · have hh := List.all_eq_true.mp he (pt i) hx
    have hi : first 3 (pt i) = true := decide_eq_true i.isLt
    simp [hi] at hh
  · exact h x hx ha

/-- At least one of the three completions fails in the presence of E. -/
theorem obstruction {G : Family} (nf : NoFour G) {E a b c : Edge}
    (mem : Member G E) (he : avoids (first 3) E = true)
    {i j k : C} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ha : a ∈ picks free23 7) (hb : b ∈ picks free23 7) (hc : c ∈ picks free23 7)
    (ea : DisjointEdges E a) (eb : DisjointEdges E b) (ec : DisjointEdges E c)
    (ab : DisjointEdges a b) (ac : DisjointEdges a c) (bc : DisjointEdges b c) :
    1 ≤ loss G i a + loss G j b + loss G k c := by
  have bad : G (pt i::a) = true → G (pt j::b) = true → G (pt k::c) = true → False :=
    fun m1 m2 m3 => nf _ _ _ _ mem ⟨valid i ha,m1⟩ ⟨valid j hb,m2⟩ ⟨valid k hc,m3⟩
      (avoid_centre he i ea) (avoid_centre he j eb) (avoid_centre he k ec)
      (separate ij ha hb ab) (separate ik ha hc ac) (separate jk hb hc bc)
  unfold loss
  split <;> split <;> split <;> first | omega | exact False.elim (bad (by assumption) (by assumption) (by assumption))

theorem outsideA {a : Edge} (ha : a ∈ picks free22 7) : DisjointEdges earlyA a := by
  have h : disj earlyA free22 = true := by decide +kernel
  exact fun x hx hx' => (disj_spec _ _).mp h x hx ((sub_free ha).subset hx')

theorem shifted_A {G : Family} (shift : Shifted G) (ext : 0 < misses G (first 3)) :
    Member G earlyA := by
  let ys := allEdges.filter (fun e => G e && avoids (first 3) e)
  have hy : 0 < ys.length := ext
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil ys (List.ne_nil_of_length_pos hy)
  obtain ⟨u,h⟩ := List.mem_filter.mp he
  obtain ⟨g,avoid⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨early_facts.1,shift _ _ early_facts.1 ⟨u,g⟩ (first_two e u avoid).1⟩

/-- A single exterior forces at least C(22,7) distinct holes. -/
theorem one {G : Family} (shift : Shifted G) (nf : NoFour G) (ext : 0 < misses G (first 3)) :
    170544 ≤ missing G := by
  have mem := shifted_A shift ext
  have he := early_facts.2.2.2.1
  have into : free22.Sublist free23 := by decide +kernel
  have agg := three_draws (show free22.Nodup by decide +kernel) 7
    (by decide +kernel) (by decide +kernel) (loss G 0) (loss G 1) (loss G 2) 1 (by
      intro a ha b hb c hc ab ac bc
      exact obstruction nf mem he (by decide) (by decide) (by decide)
        (in23 ha into) (in23 hb into) (in23 hc into)
        (outsideA ha) (outsideA hb) (outsideA hc) ab ac bc)
  have n : (picks free22 7).length = 170544 := by
    rw [picks_length]; decide +kernel
  rw [n] at agg
  have h0 := charge22 G 0
  have h1 := charge22 G 1
  have h2 := charge22 G 2
  have h := charges G
  omega

end Witness
end EMC
#print axioms EMC.Witness.one


/-! ## Two.lean -/

namespace EMC.Witness
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem shifted_B {G : Family} (shift : Shifted G) (two : 2 ≤ misses G (first 3)) :
    Member G earlyB := by
  let ext := fun e => G e && avoids (first 3) e
  have hn : (allEdges.filter ext).Nodup := allEdges_nodup.filter _
  obtain ⟨e,he,hne⟩ := large_list hn two earlyA
  obtain ⟨hu,hg⟩ := List.mem_filter.mp he
  obtain ⟨gm,ha⟩ := (Bool.and_eq_true _ _).mp hg
  have ub := early_facts.2.1
  exact ⟨ub,shift _ _ ub ⟨hu,gm⟩ ((first_two e hu ha).2 hne)⟩

def marked (G : Family) (i : C) (a : Edge) : Nat :=
  total (picks a 6) (fun d => loss G i (10::d) + loss G i (11::d))
def cost (G : Family) (i : C) (a : Edge) : Nat := 15 * loss G i a + marked G i a

theorem into23 {a : Edge} (ha : a ∈ picks free21 7) : a ∈ picks free23 7 :=
  in23 ha (by decide +kernel)

theorem sep_pool {E a : Edge} (h : disj E free21 = true) (ha : a ∈ picks free21 7) :
    DisjointEdges E a :=
  fun x hx hx' => (disj_spec _ _).mp h x hx ((sub_free ha).subset hx')

theorem mark_disjoint {a b d : Edge} (hd : d ∈ picks a 6) (hb : b ∈ picks free21 7)
    (ab : DisjointEdges a b) {z : Point} (hz : z ∉ free21) : DisjointEdges (z::d) b := by
  intro x hx hy
  rcases List.mem_cons.mp hx with rfl | h
  · exact hz ((sub_free hb).subset hy)
  · exact ab x ((sub_free hd).subset h) hy

theorem marked_obstruction {G : Family} (nf : NoFour G) {E a b c d : Edge}
    (mem : Member G E) (he : avoids (first 3) E = true) (sep : disj E free21 = true)
    {z : Point} (zfree : z ∉ free21) (ze : z ∉ E) (zu : (z::free21).Sublist free23)
    {i j k : C} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ha : a ∈ picks free21 7) (hb : b ∈ picks free21 7) (hc : c ∈ picks free21 7)
    (ab : DisjointEdges a b) (ac : DisjointEdges a c) (bc : DisjointEdges b c)
    (hd : d ∈ picks a 6) (jb : loss G j b = 0) (kc : loss G k c = 0) :
    1 ≤ loss G i (z::d) := by
  have wz : z :: d ∈ picks free23 7 := (mem_picks _ _ _).mpr
    ⟨(((sub_free hd).trans (sub_free ha)).cons_cons z).trans zu,by simp [length_free hd]⟩
  have ez : DisjointEdges E (z::d) := by
    intro x hx hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact ze hx
    · exact sep_pool sep ha x hx ((sub_free hd).subset h)
  have bound := obstruction nf mem he ij ik jk wz (into23 hb) (into23 hc)
    ez (sep_pool sep hb) (sep_pool sep hc) (mark_disjoint hd hb ab zfree)
    (mark_disjoint hd hc ac zfree) bc
  omega

/-- If the other two unmarked slots are present then each of the
seven possible drops in this slot fails for both marks. -/
theorem penalty {G : Family} (nf : NoFour G) (ma : Member G earlyA) (mb : Member G earlyB)
    {a b c : Edge} {i j k : C} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ha : a ∈ picks free21 7) (hb : b ∈ picks free21 7) (hc : c ∈ picks free21 7)
    (ab : DisjointEdges a b) (ac : DisjointEdges a c) (bc : DisjointEdges b c)
    (jb : loss G j b = 0) (kc : loss G k c = 0) : 14 ≤ marked G i a := by
  have len : (picks a 6).length = 7 := by
    rw [picks_length,length_free ha]; decide +kernel
  have n : total (picks a 6) (fun _ => 2) = 14 := by rw [const,len]
  rw [← n]
  apply mono
  intro d hd
  have ten := marked_obstruction nf mb early_facts.2.2.2.2.1 (by decide +kernel)
    (z:=10) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ij ik jk ha hb hc ab ac bc hd jb kc
  have eleven := marked_obstruction nf ma early_facts.2.2.2.1 (by decide +kernel)
    (z:=11) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ij ik jk ha hb hc ab ac bc hd jb kc
  omega

/-- One bare failure costs 15+14. Two cost at least 30. -/
theorem local_cost {G : Family} (nf : NoFour G) (ma : Member G earlyA) (mb : Member G earlyB)
    (a : Edge) (ha : a ∈ picks free21 7) (b : Edge) (hb : b ∈ picks free21 7)
    (c : Edge) (hc : c ∈ picks free21 7)
    (ab : DisjointEdges a b) (ac : DisjointEdges a c) (bc : DisjointEdges b c) :
    29 ≤ cost G 0 a + cost G 1 b + cost G 2 c := by
  have sep : disj earlyA free21 = true := by decide +kernel
  have base := obstruction nf ma early_facts.2.2.2.1 (i:=0) (j:=1) (k:=2)
    (by decide) (by decide) (by decide) (into23 ha) (into23 hb) (into23 hc)
    (sep_pool sep ha) (sep_pool sep hb) (sep_pool sep hc) ab ac bc
  have pa := penalty nf ma mb (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
    ha hb hc ab ac bc
  have pb := penalty nf ma mb (i:=1) (j:=0) (k:=2) (by decide) (by decide) (by decide)
    hb ha hc (symD ab) bc ac
  have pc := penalty nf ma mb (i:=2) (j:=0) (k:=1) (by decide) (by decide) (by decide)
    hc ha hb (symD ac) (symD bc) ab
  unfold cost
  omega

/-- A marked six-set contributes at most 15 times across all bare choices. -/
theorem cost_bound (G : Family) (i : C) :
    total (picks free21 7) (cost G i) ≤ 15*charge G i := by
  have h := shadow (show free21.Nodup by decide +kernel) 6
    (fun d => loss G i (10::d) + loss G i (11::d))
  have hl : free21.length - 6 = 15 := by decide +kernel
  rw [hl,add (picks free21 6)] at h
  simp only [Nat.reduceAdd] at h
  unfold cost marked
  rw [add,mul]
  apply Nat.le_trans (Nat.add_le_add (Nat.le_refl _) h)
  rw [← Nat.mul_add,← Nat.add_assoc]
  exact Nat.mul_le_mul_left _ (charge21 G i)

/-- Two distinct exteriors force 224808 missing three-star edges. -/
theorem two {G : Family} (shift : Shifted G) (nf : NoFour G)
    (ext : 2 ≤ misses G (first 3)) : 224808 ≤ missing G := by
  have ma := shifted_A shift (by omega)
  have mb := shifted_B shift ext
  have agg := three_draws (show free21.Nodup by decide +kernel) 7
    (by decide +kernel) (by decide +kernel) (cost G 0) (cost G 1) (cost G 2) 29
    (local_cost nf ma mb)
  have n : (picks free21 7).length = 116280 := by rw [picks_length]; decide +kernel
  rw [n] at agg
  have h0 := cost_bound G 0
  have h1 := cost_bound G 1
  have h2 := cost_bound G 2
  have h := charges G
  omega

end EMC.Witness
#print axioms EMC.Witness.penalty
#print axioms EMC.Witness.local_cost
#print axioms EMC.Witness.two


/-! ## Traces.lean -/

namespace EMC.Trace
open Sampling
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def tail : Edge := [5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32]
def sectionCount (G : Family) (u xs : Edge) (k : Nat) :=
  ((picks xs k).filter (fun a => G (u ++ a))).length

def single (G : Family) (i : Point) := sectionCount G [i] tail 7
def pair (G : Family) (i j : Point) := sectionCount G [i,j] tail 6
def singles (G : Family) := single G 0 + single G 1 + single G 2 + single G 3 + single G 4
def pairs (G : Family) :=
  pair G 0 1 +
  pair G 0 2 +
  pair G 0 3 +
  pair G 0 4 +
  pair G 1 2 +
  pair G 1 3 +
  pair G 1 4 +
  pair G 2 3 +
  pair G 2 4 +
  pair G 3 4
def large (G : Family) :=
  sectionCount G [0,1,2] tail 5 +
  sectionCount G [0,1,3] tail 5 +
  sectionCount G [0,2,3] tail 5 +
  sectionCount G [1,2,3] tail 5 +
  sectionCount G [0,1,2,3] tail 4 +
  sectionCount G [0,1,4] tail 5 +
  sectionCount G [0,2,4] tail 5 +
  sectionCount G [1,2,4] tail 5 +
  sectionCount G [0,1,2,4] tail 4 +
  sectionCount G [0,3,4] tail 5 +
  sectionCount G [1,3,4] tail 5 +
  sectionCount G [0,1,3,4] tail 4 +
  sectionCount G [2,3,4] tail 5 +
  sectionCount G [0,2,3,4] tail 4 +
  sectionCount G [1,2,3,4] tail 4 +
  sectionCount G [0,1,2,3,4] tail 3

theorem split (G : Family) (u xs : Edge) (x : Point) (k : Nat) :
    sectionCount G u (x::xs) (k+1) =
    sectionCount G u xs (k+1) + sectionCount G (u ++ [x]) xs k := by
  unfold sectionCount
  rw [picks,List.filter_append,List.length_append,List.filter_map,List.length_map]
  simp [Function.comp_def]

theorem miss_count (G : Family) (k : Nat) :
    misses G (first k) = sectionCount G [] (points.filter fun x => !(first k x)) 8 := by
  unfold misses card allEdges sectionCount
  rw [← List.filter_filter, filter_picks]
  simp

theorem no_empty {G : Family} (cov : Covers G (first 5)) : sectionCount G [] tail 8 = 0 := by
  have ht : (points.filter fun x => !(first 5 x)) = tail := by decide +kernel
  rw [← ht, ← miss_count]
  unfold misses card
  rw [List.filter_eq_nil_iff.mpr (by
    intro x hx h
    obtain ⟨hg,ha⟩ := (Bool.and_eq_true _ _).mp h
    have m := cov x hx hg
    simp [Star,ha] at m)]
  rfl

theorem trace_count {G : Family} (cov : Covers G (first 5)) :
    card G = singles G + pairs G + large G := by
  have hp : points = 0::1::2::3::4::tail := by decide +kernel
  change sectionCount G [] points 8 = _
  rw [hp]
  simp only [split, List.nil_append, List.cons_append, Nat.reduceAdd, singles, pairs, large,
    single, pair, no_empty cov]
  omega

theorem exterior_count {G : Family} (cov : Covers G (first 5)) :
    misses G (first 3) = single G 3 + single G 4 + pair G 3 4 := by
  have hp : (points.filter fun x => !(first 3 x)) = 3::4::tail := by decide +kernel
  rw [miss_count,hp]
  simp only [split, List.nil_append, List.cons_append, Nat.reduceAdd, single, pair, no_empty cov]
  omega

theorem section_bound (G : Family) (u : Edge) (k : Nat) :
    sectionCount G u tail k ≤ binom 28 k := by
  unfold sectionCount
  have h := List.length_filter_le (fun a => G (u ++ a)) (picks tail k)
  rw [picks_length,show tail.length = 28 by decide] at h
  exact h

theorem large_bound (G : Family) : large G ≤ 1088451 := by
  have h3 : binom 28 3 = 3276 := by decide +kernel
  have h4 : binom 28 4 = 20475 := by decide +kernel
  have h5 : binom 28 5 = 98280 := by decide +kernel
  have h012 := section_bound G [0,1,2] 5
  have h013 := section_bound G [0,1,3] 5
  have h023 := section_bound G [0,2,3] 5
  have h123 := section_bound G [1,2,3] 5
  have h0123 := section_bound G [0,1,2,3] 4
  have h014 := section_bound G [0,1,4] 5
  have h024 := section_bound G [0,2,4] 5
  have h124 := section_bound G [1,2,4] 5
  have h0124 := section_bound G [0,1,2,4] 4
  have h034 := section_bound G [0,3,4] 5
  have h134 := section_bound G [1,3,4] 5
  have h0134 := section_bound G [0,1,3,4] 4
  have h234 := section_bound G [2,3,4] 5
  have h0234 := section_bound G [0,2,3,4] 4
  have h1234 := section_bound G [1,2,3,4] 4
  have h01234 := section_bound G [0,1,2,3,4] 3
  unfold large
  omega

theorem earlier_refl (a : Edge) : Earlier a a := by
  induction a with
  | nil => trivial
  | cons _ _ ih => exact ⟨Nat.le_refl _,ih⟩

/-- Deleting any one point from an increasing list and prepending a
smaller one gives a coordinatewise earlier list. -/
theorem earlier_drop {a b : Edge} (sub : b.Sublist a)
    (len : b.length + 1 = a.length) (sort : a.Pairwise (fun i j => i.val < j.val))
    (x : Point) (low : ∀ y ∈ a, x.val ≤ y.val) : Earlier (x::b) a := by
  induction sub generalizing x with
  | slnil => simp at len
  | @cons a b y sub ih =>
    have eq := sub.eq_of_length (by simpa using len)
    subst a
    exact ⟨low y (by simp),earlier_refl _⟩
  | @cons_cons a b y sub ih =>
    obtain ⟨prev,rest⟩ := List.pairwise_cons.mp sort
    exact ⟨low y (by simp),ih (by simpa using len) rest y (fun z hz => Nat.le_of_lt (prev z hz))⟩

theorem moved {G : Family} (shift : Shifted G) {i j : Point} (ij : i.val < j.val)
    (hj : j.val < 5) {a b : Edge} (ha : a ∈ picks tail 7) (hb : b ∈ picks a 6)
    (mem : G (i::a) = true) : G (i::j::b) = true := by
  have hi : ∀ i : Fin 5, (⟨i.val,Nat.lt_trans i.isLt (by decide)⟩ :: tail).Sublist points := by decide +kernel
  have hij : ∀ i j : Fin 5, i.val < j.val →
      (⟨i.val,Nat.lt_trans i.isLt (by decide)⟩ :: ⟨j.val,Nat.lt_trans j.isLt (by decide)⟩ :: tail).Sublist points := by decide +kernel
  obtain ⟨sa,la⟩ := (mem_picks _ _ _).mp ha
  obtain ⟨sb,lb⟩ := (mem_picks _ _ _).mp hb
  have ua : (i::a) ∈ allEdges := (mem_picks _ _ _).mpr
    ⟨(sa.cons_cons i).trans (hi ⟨i.val,by omega⟩),by simp [la]⟩
  have ub : (i::j::b) ∈ allEdges := (mem_picks _ _ _).mpr
    ⟨(((sb.trans sa).cons_cons j).cons_cons i).trans
      (hij ⟨i.val,by omega⟩ ⟨j.val,hj⟩ ij),by simp [lb]⟩
  have hs : tail.Pairwise (fun x y => x.val < y.val) := by decide +kernel
  have small : ∀ y ∈ tail, 5 ≤ y.val := by decide +kernel
  exact shift _ _ ub ⟨ua,mem⟩ ⟨Nat.le_refl _,earlier_drop sb (by omega) (hs.sublist sa) j
    (fun y hy => Nat.le_trans (Nat.le_of_lt hj) (small y (sa.subset hy)))⟩

theorem drop_bound {G : Family} (shift : Shifted G) {i j : Point} (ij : i.val < j.val)
    (hj : j.val < 5) : 7 * single G i ≤ 22 * pair G i j := by
  let f := fun b : Edge => if G (i::j::b) then 1 else 0
  let q := fun a : Edge => if G (i::a) then 1 else 0
  have upper := shadow (show tail.Nodup by decide +kernel) 6 f
  have sg : single G i = total (picks tail 7) q := (count _ (fun a => G (i::a))).symm
  have pr : pair G i j = total (picks tail 6) f := (count _ (fun b => G (i::j::b))).symm
  rw [sg, pr, ← mul]
  apply Nat.le_trans _ upper
  apply mono
  intro a ha
  by_cases h : G (i::a) = true
  · have eq : total (picks a 6) f = total (picks a 6) (fun _ => 1) := by
      apply Sampling.congr
      intro b hb
      simp [f,moved shift ij hj ha hb h]
    rw [eq,const,picks_length,Witness.length_free ha]
    simp only [q,h,↓reduceIte]
    decide +kernel
  · simp [q,h]

end EMC.Trace

#print axioms EMC.Trace.trace_count
#print axioms EMC.Trace.exterior_count
#print axioms EMC.Trace.drop_bound


/-! ## Dummy.lean -/

namespace EMC
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- Exact external rank-seven proposition on 29 points, upper bound only. -/
def Lopez29 : Prop :=
  let U := picks (List.finRange 29) 7
  let D := fun (a b : List (Fin 29)) => ∀ x ∈ a, x ∉ b
  ∀ H : List (Fin 29) → Bool,
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
      H a = true → H b = true → H c = true → H d = true →
      D a b → D a c → D a d → D b c → D b d → D c d → False) →
    (U.filter H).length ≤ 902980

namespace Dummy
abbrev Small := List (Fin 29)
abbrev Label := Fin 5
abbrev Trace := List Label
def smallEdges := picks (List.finRange 29) 7
abbrev Apart {α : Type} (a b : List α) : Prop := ∀ x ∈ a, x ∉ b
abbrev Apart4 (u v w z : Trace) : Prop :=
  Apart u v ∧ Apart u w ∧ Apart u z ∧ Apart v w ∧ Apart v z ∧ Apart w z

/-- Only three pairs occur in the certificate. Labels are zero-based. -/
inductive Pair where
  | p12 | p15 | p25
  deriving DecidableEq, Repr
def Pair.pair : Pair → Trace
  | .p12 => [0,1] | .p15 => [0,4] | .p25 => [1,4]
def Pair.rest1 : Pair → Label
  | .p12 => 2 | .p15 => 1 | .p25 => 0
def Pair.rest2 : Pair → Label
  | .p12 => 3 | .p15 => 2 | .p25 => 2
def Pair.rest3 : Pair → Label
  | .p12 => 4 | .p15 => 3 | .p25 => 3
open Pair

def centre (x : Label) : Point := ⟨x.val,by omega⟩
def tailPoint (x : Fin 29) : Point := ⟨x.val + 4,by omega⟩
def liftEdge (u : Trace) (a : Small) : Edge :=
  u.map centre ++ (a.filter fun x => x != 0).map tailPoint

/-- The non-dummy points 1..28 go to the common tail 5..32. -/
theorem lift_disjoint {a b : Small} {u v : Trace} (h : Apart a b) (l : Apart u v) :
    DisjointEdges (liftEdge u a) (liftEdge v b) := by
  intro x hx hy
  simp only [liftEdge,List.mem_append,List.mem_map,List.mem_filter] at hx hy
  rcases hx with ⟨i,hi,rfl⟩ | ⟨i,⟨hi,hni⟩,rfl⟩ <;>
    rcases hy with ⟨j,hj,eq⟩ | ⟨j,⟨hj,hnj⟩,eq⟩
  · have e : j = i := Fin.ext (congrArg (fun x : Point => x.val) eq)
    exact l i hi (e ▸ hj)
  · have e : j.val + 4 = i.val := congrArg Fin.val eq
    simp at hnj
    omega
  · have e : j.val = i.val + 4 := congrArg Fin.val eq
    simp at hni
    omega
  · have e : j.val + 4 = i.val + 4 := congrArg Fin.val eq
    have ej : j = i := Fin.ext (by omega)
    exact h i hi (ej ▸ hj)

/-- Dummy members complete the named pair. Ordinary members can take
any of the first four labels and any of the three complementary labels. -/
def Eligible (G : Family) (p : Pair) (a : Small) : Prop :=
  if 0 ∈ a then Member G (liftEdge p.pair a)
  else ∀ i : Label, (i.val < 4 ∨ i = p.rest1 ∨ i = p.rest2 ∨ i = p.rest3) →
    Member G (liftEdge [i] a)

noncomputable def family (G : Family) (p : Pair) : Small → Bool := by
  classical
  exact fun a => decide (Eligible G p a)

theorem paired {G : Family} {p : Pair} {a : Small}
    (m : family G p a = true) (h : 0 ∈ a) : Member G (liftEdge p.pair a) := by
  have he : Eligible G p a := by simpa [family] using m
  simpa [Eligible, h] using he

theorem single {G : Family} {p : Pair} {a : Small} {i : Label}
    (m : family G p a = true) (h : 0 ∉ a)
    (hi : i.val < 4 ∨ i = p.rest1 ∨ i = p.rest2 ∨ i = p.rest3) :
    Member G (liftEdge [i] a) := by
  have he : Eligible G p a := by simpa [family] using m
  simp only [Eligible, h, ↓reduceIte] at he
  exact he i hi

/-- Four disjoint members of the auxiliary family would lift to a
matching in the original family, with zero or one dummy slot. -/
theorem forbid {G : Family} (nf : NoFour G) (p : Pair) (a b c d : Small)
    (ma : family G p a = true) (mb : family G p b = true)
    (mc : family G p c = true) (md : family G p d = true)
    (ab : Apart a b) (ac : Apart a c) (ad : Apart a d)
    (bc : Apart b c) (bd : Apart b d) (cd : Apart c d) : False := by
  have force : ∀ u v w z : Trace,
      Member G (liftEdge u a) → Member G (liftEdge v b) →
      Member G (liftEdge w c) → Member G (liftEdge z d) → Apart4 u v w z → False := by
    rintro u v w z m1 m2 m3 m4 ⟨uv,uw,uz,vw,vz,wz⟩
    exact nf _ _ _ _ m1 m2 m3 m4 (lift_disjoint ab uv) (lift_disjoint ac uw)
      (lift_disjoint ad uz) (lift_disjoint bc vw) (lift_disjoint bd vz) (lift_disjoint cd wz)
  by_cases ha : 0 ∈ a
  · have hb : 0 ∉ b := ab 0 ha
    have hc : 0 ∉ c := ac 0 ha
    have hd : 0 ∉ d := ad 0 ha
    apply force (p.pair) ([p.rest1]) ([p.rest2]) ([p.rest3])
    · exact paired ma ha
    · exact single mb hb (Or.inr (by left; rfl))
    · exact single mc hc (Or.inr (by right; left; rfl))
    · exact single md hd (Or.inr (by right; right; rfl))
    · cases p <;> simp [Apart4, Apart, pair, rest1, rest2, rest3]
  by_cases hb : 0 ∈ b
  · have hc : 0 ∉ c := bc 0 hb
    have hd : 0 ∉ d := bd 0 hb
    apply force ([p.rest1]) (p.pair) ([p.rest2]) ([p.rest3])
    · exact single ma ha (Or.inr (by left; rfl))
    · exact paired mb hb
    · exact single mc hc (Or.inr (by right; left; rfl))
    · exact single md hd (Or.inr (by right; right; rfl))
    · cases p <;> simp [Apart4, Apart, pair, rest1, rest2, rest3]
  by_cases hc : 0 ∈ c
  · have hd : 0 ∉ d := cd 0 hc
    apply force ([p.rest1]) ([p.rest2]) (p.pair) ([p.rest3])
    · exact single ma ha (Or.inr (by left; rfl))
    · exact single mb hb (Or.inr (by right; left; rfl))
    · exact paired mc hc
    · exact single md hd (Or.inr (by right; right; rfl))
    · cases p <;> simp [Apart4, Apart, pair, rest1, rest2, rest3]
  by_cases hd : 0 ∈ d
  · apply force ([p.rest1]) ([p.rest2]) ([p.rest3]) (p.pair)
    · exact single ma ha (Or.inr (by left; rfl))
    · exact single mb hb (Or.inr (by right; left; rfl))
    · exact single mc hc (Or.inr (by right; right; rfl))
    · exact paired md hd
    · cases p <;> simp [Apart4, Apart, pair, rest1, rest2, rest3]
  apply force [0] [1] [2] [3]
  · exact single ma ha (Or.inl (by decide))
  · exact single mb hb (Or.inl (by decide))
  · exact single mc hc (Or.inl (by decide))
  · exact single md hd (Or.inl (by decide))
  · simp [Apart4, Apart]

noncomputable def size (G : Family) (p : Pair) : Nat :=
  (smallEdges.filter (family G p)).length

theorem bound (lopez : Lopez29) {G : Family} (nf : NoFour G) (p : Pair) :
    size G p ≤ 902980 := by
  apply lopez (family G p)
  intro a _ b _ c _ d _
  exact forbid nf p a b c d

/-- Only counting identities are needed from the sample here.
No upper bound on a rank-seven family is built into them. -/
structure Marginals (G : Family) (s : Stats) : Prop where
  count12 : 1184040000*s.x5 + 376740000*s.y12 = 4000*s.n*(size G .p12 : Int)
  count15 : 1184040000*s.x4 + 376740000*s.y15 = 4000*s.n*(size G .p15 : Int)
  count25 : 1184040000*s.x4 + 376740000*s.y25 = 4000*s.n*(size G .p25 : Int)

theorem rank_seven (lopez : Lopez29) {G : Family} (nf : NoFour G)
    {s : Stats} (hn : 0 < s.n) (h : Marginals G s) : s.RankSeven := by
  have lo : ∀ p : Pair, 4000*s.n*(size G p : Int) ≤ 902980*4000*s.n := by
    intro p
    have hb := bound lopez nf p
    have hmul := Int.mul_le_mul_of_nonneg_left (show (size G p : Int) ≤ 902980 by omega)
      (show 0 ≤ 4000*s.n by omega)
    omega
  constructor
  · unfold Stats.lopez
    rw [h.count12]
    have := lo .p12
    omega
  · unfold Stats.lopez
    rw [h.count15]
    have := lo .p15
    omega
  · unfold Stats.lopez
    rw [h.count25]
    have := lo .p25
    omega

end Dummy
end EMC
#print axioms EMC.Dummy.lift_disjoint
#print axioms EMC.Dummy.forbid
#print axioms EMC.Dummy.bound
#print axioms EMC.Dummy.rank_seven


/-! ## DummyCounts.lean -/

namespace EMC.Dummy
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def smallTail : Small := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28]
def Pair.lastLabel : Pair → Label
  | .p12 => 4 | .p15 => 3 | .p25 => 3

theorem picks_map {α β : Type} (f : α → β) (xs : List α) (k : Nat) :
    picks (xs.map f) k = (picks xs k).map (List.map f) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.map_cons,picks,ih,List.map_append,List.map_map]
      rfl

theorem to_tail {k : Nat} {a : Small} (ha : a ∈ picks smallTail k) :
    a.map tailPoint ∈ picks EMC.Trace.tail k := by
  rw [← show smallTail.map tailPoint = EMC.Trace.tail by decide +kernel,picks_map]
  exact List.mem_map.mpr ⟨a,ha,rfl⟩

theorem remove {k : Nat} {a : Small} (ha : a ∈ picks smallTail k) :
    0 ∉ a ∧ (a.filter fun x => x != 0) = a := by
  have hn : 0 ∉ a := fun h =>
    (show (0 : Fin 29) ∉ smallTail by decide +kernel) (((mem_picks _ _ _).mp ha).1.subset h)
  refine ⟨hn,List.filter_eq_self.mpr ?_⟩
  intro x hx
  have : x ≠ 0 := by intro e; subst x; exact hn hx
  simp [this]

theorem single_valid (i : Label) {a : Edge} (ha : a ∈ picks EMC.Trace.tail 7) :
    centre i :: a ∈ allEdges := by
  have hi : ∀ j : Label, (centre j :: EMC.Trace.tail).Sublist points := by decide +kernel
  obtain ⟨sub,len⟩ := (mem_picks _ _ _).mp ha
  exact (mem_picks _ _ _).mpr ⟨(sub.cons_cons _).trans (hi i),by simp [len]⟩

theorem pair_valid (p : Pair) {a : Edge} (ha : a ∈ picks EMC.Trace.tail 6) :
    p.pair.map centre ++ a ∈ allEdges := by
  have hp : (p.pair.map centre ++ EMC.Trace.tail).Sublist points := by cases p <;> decide +kernel
  have hp' : p.pair.length = 2 := by cases p <;> rfl
  obtain ⟨sub,len⟩ := (mem_picks _ _ _).mp ha
  exact (mem_picks _ _ _).mpr ⟨(sub.append_left _).trans hp,by simp [len,hp']⟩

theorem ordinary {G : Family} (shift : Shifted G) (p : Pair) {a : Small}
    (ha : a ∈ picks smallTail 7) :
    family G p a = G (centre p.lastLabel :: a.map tailPoint) := by
  obtain ⟨nz,filt⟩ := remove ha
  have hu := to_tail ha
  apply Bool.eq_iff_iff.mpr
  have eq : family G p a = true ↔ Eligible G p a := by simp [family]
  rw [eq]
  simp only [Eligible, nz, ↓reduceIte, liftEdge, filt, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  constructor
  · intro h
    exact (h p.lastLabel (by cases p <;> decide +kernel)).2
  · intro h i hi
    have le : i.val ≤ p.lastLabel.val := by
      have aux : ∀ j : Label, (j.val < 4 ∨ j = p.rest1 ∨ j = p.rest2 ∨ j = p.rest3) →
          j.val ≤ p.lastLabel.val := by cases p <;> decide +kernel
      exact aux i hi
    exact ⟨single_valid i hu,shift _ _ (single_valid i hu)
      ⟨single_valid p.lastLabel hu,h⟩ ⟨le,EMC.Trace.earlier_refl _⟩⟩

theorem with_dummy (G : Family) (p : Pair) {a : Small} (ha : a ∈ picks smallTail 6) :
    family G p (0::a) = G (p.pair.map centre ++ a.map tailPoint) := by
  apply Bool.eq_iff_iff.mpr
  have eq : family G p (0::a) = true ↔ Eligible G p (0::a) := by simp [family]
  rw [eq]
  have filt := (remove ha).2
  have valid := pair_valid p (to_tail ha)
  simp [Eligible,Member,liftEdge,filt,valid]

theorem convert_count (G : Family) (u : Edge) (k : Nat) (test : Small → Bool)
    (h : ∀ a ∈ picks smallTail k, test a = G (u ++ a.map tailPoint)) :
    ((picks smallTail k).filter test).length = EMC.Trace.sectionCount G u EMC.Trace.tail k := by
  unfold EMC.Trace.sectionCount
  rw [← show smallTail.map tailPoint = EMC.Trace.tail by decide +kernel,picks_map,
      List.filter_map,List.length_map]
  exact congrArg List.length (List.filter_congr h)

/-- Splitting at the dummy counts the two types separately. -/
theorem size_formula {G : Family} (shift : Shifted G) (p : Pair) :
    size G p = EMC.Trace.single G (centre p.lastLabel) +
      EMC.Trace.sectionCount G (p.pair.map centre) EMC.Trace.tail 6 := by
  unfold size smallEdges
  rw [show List.finRange 29 = 0::smallTail by decide +kernel,picks,List.filter_append,
    List.length_append,List.filter_map,List.length_map]
  apply congr (congrArg Nat.add (convert_count G [centre p.lastLabel] 7 (family G p) (fun _ ha => ordinary shift p ha)))
  exact convert_count G (p.pair.map centre) 6 (fun a => family G p (0::a)) (fun _ ha => with_dummy G p ha)

end EMC.Dummy

#print axioms EMC.Dummy.size_formula


/-! ## Accounting.lean -/

namespace EMC.Trace
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

/-- Uniform slot marginals after summing over the entire experiment. -/
structure Marginals (G : Family) (s : Stats) : Prop where
  x1 : 1184040*s.x1 = 4*s.n*(single G 0 : Int)
  x2 : 1184040*s.x2 = 4*s.n*(single G 1 : Int)
  x3 : 1184040*s.x3 = 4*s.n*(single G 2 : Int)
  x4 : 1184040*s.x4 = 4*s.n*(single G 3 : Int)
  x5 : 1184040*s.x5 = 4*s.n*(single G 4 : Int)
  y12 : 376740*s.y12 = 4*s.n*(pair G 0 1 : Int)
  y13 : 376740*s.y13 = 4*s.n*(pair G 0 2 : Int)
  y14 : 376740*s.y14 = 4*s.n*(pair G 0 3 : Int)
  y15 : 376740*s.y15 = 4*s.n*(pair G 0 4 : Int)
  y23 : 376740*s.y23 = 4*s.n*(pair G 1 2 : Int)
  y24 : 376740*s.y24 = 4*s.n*(pair G 1 3 : Int)
  y25 : 376740*s.y25 = 4*s.n*(pair G 1 4 : Int)
  y34 : 376740*s.y34 = 4*s.n*(pair G 2 3 : Int)
  y35 : 376740*s.y35 = 4*s.n*(pair G 2 4 : Int)
  y45 : 376740*s.y45 = 4*s.n*(pair G 3 4 : Int)
  holes : s.holes = s.n*(1088451 - (large G : Int))

theorem accounting {G : Family} {s : Stats} (cov : Covers G (first 5))
    (h : Marginals G s) : s.Accounting (card G) := by
  unfold Stats.Accounting Stats.sumX Stats.sumY
  rw [trace_count cov]
  unfold singles pairs
  rcases h with ⟨x1,x2,x3,x4,x5,y12,y13,y14,y15,y23,y24,y25,y34,y35,y45,holes⟩
  simp only [Int.natCast_add, Int.mul_sub, Int.mul_add, Int.mul_assoc] at *
  omega

theorem exterior {G : Family} {s : Stats} (cov : Covers G (first 5))
    (h : Marginals G s) : s.outer = 4000*s.n*(misses G (first 3) : Int) := by
  have x4 := h.x4
  have x5 := h.x5
  have y45 := h.y45
  unfold Stats.outer
  rw [exterior_count cov]
  simp only [Int.natCast_add, Int.mul_add, Int.mul_assoc] at *
  omega

theorem drop_row {n x y : Int} {u v : Nat} (hn : 0 < n)
    (hx : 1184040*x = 4*n*(u : Int)) (hy : 376740*y = 4*n*(v : Int))
    (le : 7*u ≤ 22*v) : x ≤ y := by
  have h := Int.mul_le_mul_of_nonneg_left (show 7*(u : Int) ≤ 22*(v : Int) by omega)
    (show 0 ≤ 4*n by omega)
  rw [Int.mul_left_comm _ 7 _,Int.mul_left_comm _ 22 _,← hx,← hy] at h
  omega

theorem dummy_counts {G : Family} {s : Stats} (shift : Shifted G)
    (h : Marginals G s) : Dummy.Marginals G s := by
  have q12 : Dummy.size G .p12 = single G 4 + pair G 0 1 := Dummy.size_formula shift .p12
  have q15 : Dummy.size G .p15 = single G 3 + pair G 0 4 := Dummy.size_formula shift .p15
  have q25 : Dummy.size G .p25 = single G 3 + pair G 1 4 := Dummy.size_formula shift .p25
  have x4 := h.x4
  have x5 := h.x5
  have y12 := h.y12
  have y15 := h.y15
  have y25 := h.y25
  constructor <;> simp only [q12,q15,q25,Int.natCast_add,Int.mul_add,Int.mul_assoc] at * <;> omega

end EMC.Trace

#print axioms EMC.Trace.accounting
#print axioms EMC.Trace.dummy_counts


/-! ## Draw.lean -/

namespace EMC.Draw
open Sampling
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

structure Slot where
  seven : Edge
  six : Edge

abbrev Part := List Slot

def draw : Nat → Edge → List Part
  | 0, _ => [[]]
  | r+1, xs =>
    (picks xs 7).flatMap fun a =>
      (picks a 6).flatMap fun b =>
        (draw r (rest xs a)).map (fun l => Slot.mk a b :: l)

def population := draw 4 Trace.tail

def Valid (xs : Edge) (s : Slot) := s.seven ∈ picks xs 7 ∧ s.six ∈ picks s.seven 6
def Apart (s t : Slot) := DisjointEdges s.seven t.seven

theorem valid (r : Nat) (xs : Edge) {l : Part} (h : l ∈ draw r xs) :
    l.length = r ∧ (∀ s ∈ l, Valid xs s) ∧ l.Pairwise Apart := by
  induction r generalizing l xs with
  | zero =>
    simp [draw] at h
    subst l
    simp
  | succ r ih =>
    rw [draw] at h
    obtain ⟨a,ha,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,h'⟩ := List.mem_flatMap.mp h'
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h'
    obtain ⟨len,good,pw⟩ := ih _ hm
    rw [List.pairwise_cons,List.forall_mem_cons]
    refine ⟨by simp [len],⟨⟨ha,hb⟩,?_⟩,?_,pw⟩
    · intro s hs
      exact ⟨(neighbour_mem.mp (good s hs).1).1,(good s hs).2⟩
    · intro s hs
      exact (neighbour_mem.mp (good s hs).1).2

theorem total_flat {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    total (xs.flatMap g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,Witness.total_append,ih,total]

theorem length_flat {α β : Type} (xs : List α) (g : α → List β) :
    (xs.flatMap g).length = total xs (fun x => (g x).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,ih,total]

def ways : Nat → Nat → Nat
  | 0, _ => 1
  | r+1, n => binom n 7 * (7 * ways r (n-7))
def copies : Nat → Nat → Nat
  | 0, _ => 0
  | r+1, n => ways r (n-7) + 7 * (copies r (n-7) * binom (n-7) 7)

theorem number (r : Nat) {xs : Edge} (nd : xs.Nodup) : (draw r xs).length = ways r xs.length := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih =>
    rw [draw,length_flat,ways,← picks_length,← const]
    apply Sampling.congr
    intro a ha
    rw [length_flat]
    have hn : (rest xs a).Nodup := nd.sublist List.filter_sublist
    have hl := rest_length nd (Witness.sub_free ha)
    have al := Witness.length_free ha
    simp only [List.length_map,ih hn,const,picks_length,al,
      show (rest xs a).length = xs.length-7 by omega]
    rfl

def weight (f : Slot → Nat) (a : Edge) := total (picks a 6) (fun b => f ⟨a,b⟩)

/-- Count each slot by induction on the number of ordered draws.
The recursive contribution is a sum over disjoint pairs, reversed
using the constant degree of the disjointness graph. -/
theorem marginal (r : Nat) {xs : Edge} (nd : xs.Nodup) (f : Slot → Nat) :
    total (draw r xs) (fun l => total l f) =
    copies r xs.length * total (picks xs 7) (weight f) := by
  induction r generalizing xs with
  | zero => simp [draw,total,copies]
  | succ r ih =>
    let u := ways r (xs.length-7)
    let v := copies r (xs.length-7)
    have per : ∀ a ∈ picks xs 7,
        total ((picks a 6).flatMap fun b => (draw r (rest xs a)).map
          (fun l => Slot.mk a b :: l)) (fun l => total l f) =
        u*weight f a + 7*(v*total (picks (rest xs a) 7) (weight f)) := by
      intro a ha
      have hn : (rest xs a).Nodup := nd.sublist List.filter_sublist
      have hl := rest_length nd (Witness.sub_free ha)
      have al := Witness.length_free ha
      have eq : (rest xs a).length = xs.length-7 := by omega
      rw [total_flat]
      simp only [Witness.total_map,total,add,const,number r hn,ih hn,eq]
      rw [mul, picks_length, al]
      rfl
    rw [draw,total_flat,Sampling.congr _ per,add,mul,mul,mul,regular nd]
    unfold u v
    rw [copies,Nat.add_mul,Nat.mul_assoc 7,Nat.mul_assoc (copies _ _)]

theorem size_population : population.length = ways 4 28 := by
  exact number 4 (show Trace.tail.Nodup by decide +kernel)

theorem nonempty : 0 < population.length := by rw [size_population]; decide +kernel

/-- The downward incidence estimate is tight on a full level. Applying
it to successes and failures therefore gives equality on either class. -/
theorem down_exact (P : Edge → Bool) :
    total (picks Trace.tail 7) (fun a =>
      total (picks a 6) (fun b => if P b then 1 else 0)) =
    22*((picks Trace.tail 6).filter P).length := by
  let f := fun b => if P b then 1 else 0
  let g := fun b => if P b then 0 else 1
  have nd : Trace.tail.Nodup := by decide +kernel
  have lo := shadow nd 6 f
  have hi := shadow nd 6 g
  have complement : ∀ xs : List Edge, total xs f + total xs g = xs.length := by
    intro xs
    rw [← add]
    have eq : (fun b => f b + g b) = fun _ => 1 := by
      funext b
      unfold f g
      cases P b <;> rfl
    rw [eq,const,Nat.mul_one]
  have sum : total (picks Trace.tail 7) (fun a => total (picks a 6) f) +
      total (picks Trace.tail 7) (fun a => total (picks a 6) g) = 1184040*7 := by
    rw [← add]
    have eq : (picks Trace.tail 7).length = 1184040 := by rw [picks_length]; decide +kernel
    rw [← eq,← const]
    apply Sampling.congr
    intro a ha
    rw [complement,picks_length,Witness.length_free ha]
    decide +kernel
  have base := complement (picks Trace.tail 6)
  have size : (picks Trace.tail 6).length = 376740 := by rw [picks_length]; decide +kernel
  rw [size] at base
  have size' : Trace.tail.length - 6 = 22 := by decide +kernel
  rw [size'] at lo hi
  simp only [Nat.reduceAdd] at lo hi
  rw [← count]
  change total (picks Trace.tail 7) (fun a => total (picks a 6) f) =
    22*total (picks Trace.tail 6) f
  omega

theorem uniform_seven (P : Edge → Bool) :
    1184040*total population (fun l => total l (fun s => if P s.seven then 1 else 0)) =
    4*population.length*((picks Trace.tail 7).filter P).length := by
  have eq : total (picks Trace.tail 7) (weight (fun s => if P s.seven then 1 else 0)) =
      7*((picks Trace.tail 7).filter P).length := by
    rw [← count,← mul]
    apply Sampling.congr
    intro a ha
    cases hh : P a <;> simp [weight,hh,const,picks_length,Witness.length_free ha] <;> decide +kernel
  rw [size_population,population,marginal 4 (by decide +kernel),eq]
  rw [show Trace.tail.length = 28 by decide, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have ident : 1184040*copies 4 28*7 = 4*ways 4 28 := by decide +kernel
  rw [ident]

theorem uniform_six (P : Edge → Bool) :
    376740*total population (fun l => total l (fun s => if P s.six then 1 else 0)) =
    4*population.length*((picks Trace.tail 6).filter P).length := by
  have eq : total (picks Trace.tail 7) (weight (fun s => if P s.six then 1 else 0)) =
      22*((picks Trace.tail 6).filter P).length := down_exact P
  rw [size_population,population,marginal 4 (by decide +kernel),eq]
  rw [show Trace.tail.length = 28 by decide, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have ident : 376740*copies 4 28*22 = 4*ways 4 28 := by decide +kernel
  rw [ident]

end EMC.Draw
#print axioms EMC.Draw.valid
#print axioms EMC.Draw.uniform_seven
#print axioms EMC.Draw.uniform_six


/-! ## Local.lean -/

namespace EMC.Draw
open Sampling
open Dummy (Label centre)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def rank (G : Family) (s : Slot) : Nat :=
  if G (4::s.seven) then 5 else if G (3::s.seven) then 4 else
  if G (2::s.seven) then 3 else if G (1::s.seven) then 2 else
  if G (0::s.seven) then 1 else 0

def X (G : Family) (i : Label) (s : Slot) : Nat := if G (centre i::s.seven) then 1 else 0
def Y (G : Family) (i j : Label) (s : Slot) : Nat :=
  if G (centre i::centre j::s.six) then 1 else 0

theorem rank_le (G : Family) (s : Slot) : rank G s ≤ 5 := by
  unfold rank
  repeat' first | split | omega

theorem rank_spec {G : Family} (shift : Shifted G) {s : Slot} (hs : Valid Trace.tail s)
    (i : Label) : i.val + 1 ≤ rank G s ↔ G (centre i :: s.seven) = true := by
  have step : ∀ u v : Label, u.val ≤ v.val → G (centre v :: s.seven) = true →
      G (centre u :: s.seven) = true :=
    fun u v h hv => shift _ _ (Dummy.single_valid u hs.1)
      ⟨Dummy.single_valid v hs.1,hv⟩ ⟨h,Trace.earlier_refl _⟩
  have h01 : G (1::s.seven) = true → G (0::s.seven) = true := step 0 1 (by decide)
  have h12 : G (2::s.seven) = true → G (1::s.seven) = true := step 1 2 (by decide)
  have h23 : G (3::s.seven) = true → G (2::s.seven) = true := step 2 3 (by decide)
  have h34 : G (4::s.seven) = true → G (3::s.seven) = true := step 3 4 (by decide)
  have cases5 : ∀ j : Label, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by decide +kernel
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl <;>
    simp [centre,rank] <;> split <;> grind

theorem single_member {G : Family} (shift : Shifted G) {s : Slot} (hs : Valid Trace.tail s)
    (i : Label) (hr : i.val + 1 ≤ rank G s) : Member G (centre i :: s.seven) :=
  ⟨Dummy.single_valid i hs.1,(rank_spec shift hs i).mp hr⟩

theorem pair_member {G : Family} {s : Slot} (hs : Valid Trace.tail s)
    {i j : Label} (ij : i.val < j.val) (h : G (centre i::centre j::s.six) = true) :
    Member G (centre i::centre j::s.six) := by
  have ok : ∀ x y : Label, x.val < y.val →
      (centre x :: centre y :: Trace.tail).Sublist points := by decide +kernel
  have sub := (Witness.sub_free hs.2).trans (Witness.sub_free hs.1)
  exact ⟨(mem_picks _ _ _).mpr ⟨((sub.cons_cons _).cons_cons _).trans (ok i j ij),
    by simp [Witness.length_free hs.2]⟩,h⟩

structure Good (a b c d : Slot) : Prop where
  va : Valid Trace.tail a
  vb : Valid Trace.tail b
  vc : Valid Trace.tail c
  vd : Valid Trace.tail d
  ab : Apart a b
  ac : Apart a c
  ad : Apart a d
  bc : Apart b c
  bd : Apart b d
  cd : Apart c d

theorem separate {a b : Slot} (ha : Valid Trace.tail a) (hb : Valid Trace.tail b)
    (ab : Apart a b) {u v : Dummy.Trace} (uv : Dummy.Apart u v) {w : Edge}
    (hw : w.Sublist a.seven) :
    DisjointEdges (u.map centre ++ w) (v.map centre ++ b.seven) := by
  have low : ∀ i : Label, centre i ∉ Trace.tail := by decide +kernel
  intro x hx hy
  simp only [List.mem_append,List.mem_map] at hx hy
  rcases hx with ⟨i,hi,rfl⟩ | he <;> rcases hy with ⟨j,hj,eq⟩ | hf
  · have e : j = i := Fin.ext (congrArg (fun z : Point => z.val) eq)
    exact uv i hi (e ▸ hj)
  · exact low i ((Witness.sub_free hb.1).subset hf)
  · subst x
    exact low j ((Witness.sub_free ha.1).subset (hw.subset he))
  · exact ab x (hw.subset he) hf

theorem impossible {G : Family} (nf : NoFour G) {a b c d : Slot} (good : Good a b c d)
    {u v w z : Dummy.Trace} (distinct : Dummy.Apart4 u v w z) {e : Edge}
    (he : e.Sublist a.seven)
    (ma : Member G (u.map centre ++ e)) (mb : Member G (v.map centre ++ b.seven))
    (mc : Member G (w.map centre ++ c.seven)) (md : Member G (z.map centre ++ d.seven)) :
    False := by
  rcases good with ⟨va,vb,vc,vd,ab,ac,ad,bc,bd,cd⟩
  rcases distinct with ⟨uv,uw,uz,vw,vz,wz⟩
  exact nf _ _ _ _ ma mb mc md (separate va vb ab uv he) (separate va vc ac uw he)
    (separate va vd ad uz he) (separate vb vc bc vw (.refl _))
    (separate vb vd bd vz (.refl _)) (separate vc vd cd wz (.refl _))

def ranks (G : Family) (a b c d : Slot) : Ranks :=
  ⟨rank G a, rank G b, rank G c, rank G d⟩

theorem allowed {G : Family} (shift : Shifted G) (nf : NoFour G)
    {a b c d : Slot} (h : Good a b c d)
    (ab : rank G a ≤ rank G b) (bc : rank G b ≤ rank G c) (cd : rank G c ≤ rank G d) :
    Allowed (ranks G a b c d) := by
  refine ⟨ab,bc,cd,rank_le _ _,?_⟩
  rintro ⟨m1,m2,m3,m4⟩
  exact impossible nf h (u:=[0]) (v:=[1]) (w:=[2]) (z:=[3])
    (by simp [Dummy.Apart4,Dummy.Apart]) (.refl _)
    (single_member shift h.va 0 m1) (single_member shift h.vb 1 m2)
    (single_member shift h.vc 2 m3) (single_member shift h.vd 3 m4)

theorem one_cap {G : Family} (shift : Shifted G) (nf : NoFour G)
    {a b c d : Slot} (h : Good a b c d)
    {i j k l m : Label} (lt : i.val < j.val) (dis : Dummy.Apart4 [i,j] [k] [l] [m]) :
    (Y G i j a : Int) ≤ fails (k.val+1) (l.val+1) (m.val+1)
      (rank G b) (rank G c) (rank G d) := by
  unfold Y fails
  split
  · rename_i mem
    split
    · rename_i good
      exact False.elim (impossible nf h dis (Witness.sub_free h.va.2) (pair_member h.va lt mem)
        (single_member shift h.vb k good.1) (single_member shift h.vc l good.2.1)
        (single_member shift h.vd m good.2.2))
    · decide
  · split <;> decide

theorem all_caps {G : Family} (shift : Shifted G) (nf : NoFour G)
    {a b c d : Slot} (h : Good a b c d)
    (i j k l m : Label) (lt : i.val < j.val) (dis : Dummy.Apart4 [i,j] [k] [l] [m]) :
    (total [a,b,c,d] (Y G i j) : Int) ≤ (ranks G a b c d).cap (k.val+1) (l.val+1) (m.val+1) := by
  rcases h with ⟨va,vb,vc,vd,ab,ac,ad,bc,bd,cd⟩
  have h1 := one_cap shift nf (a:=a) (b:=b) (c:=c) (d:=d)
    ⟨va,vb,vc,vd,ab,ac,ad,bc,bd,cd⟩ lt dis
  have h2 := one_cap shift nf (a:=b) (b:=a) (c:=c) (d:=d)
    ⟨vb,va,vc,vd,Witness.symD ab,bc,bd,ac,ad,cd⟩ lt dis
  have h3 := one_cap shift nf (a:=c) (b:=a) (c:=b) (d:=d)
    ⟨vc,va,vb,vd,Witness.symD ac,Witness.symD bc,cd,ab,ad,bd⟩ lt dis
  have h4 := one_cap shift nf (a:=d) (b:=a) (c:=b) (d:=c)
    ⟨vd,va,vb,vc,Witness.symD ad,Witness.symD bd,Witness.symD cd,ab,ac,bc⟩ lt dis
  simp only [total, ranks, Ranks.cap]
  omega

end EMC.Draw
#print axioms EMC.Draw.allowed
#print axioms EMC.Draw.all_caps


/-! ## Aggregate.lean -/

namespace EMC.Draw
open Sampling
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def times (L : List Part) (f : Slot → Nat) := total L (fun l => total l f)
def fact (k : Nat) := k*(k-1)
def second (L : List Part) (f : Slot → Nat) := total L (fun l => fact (total l f))
def middle (G : Family) (s : Slot) : Nat := if G (0::s.seven) && !(G (3::s.seven)) then 1 else 0

def aggregate (G : Family) (L : List Part) : Stats where
  n := L.length
  x1 := times L (X G 0)
  x2 := times L (X G 1)
  x3 := times L (X G 2)
  x4 := times L (X G 3)
  x5 := times L (X G 4)
  y12 := times L (Y G 0 1)
  y13 := times L (Y G 0 2)
  y14 := times L (Y G 0 3)
  y15 := times L (Y G 0 4)
  y23 := times L (Y G 1 2)
  y24 := times L (Y G 1 3)
  y25 := times L (Y G 1 4)
  y34 := times L (Y G 2 3)
  y35 := times L (Y G 2 4)
  y45 := times L (Y G 3 4)
  kk := second L (X G 3)
  mm := second L (middle G)
  holes := (L.length : Int)*(1088451 - (Trace.large G : Int))

theorem append (G : Family) (L R : List Part) :
    aggregate G (L++R) = (aggregate G L).plus (aggregate G R) := by
  simp only [aggregate,Stats.plus,times,second,List.length_append,Int.natCast_add,
    Witness.total_append,Int.add_mul]

theorem plus_below {s t u v : Stats} (h : s.Below t) (j : u.Below v) :
    (s.plus u).Below (t.plus v) := by
  cases h
  cases j
  constructor <;> simp only [Stats.plus] <;> omega

theorem fact_cast (k : Nat) : (fact k : Int) = (k : Int)*((k : Int)-1) := by
  cases k with
  | zero => rfl
  | succ k => simp [fact]

theorem X_hit {G : Family} (shift : Shifted G) {s : Slot} (hs : Valid Trace.tail s)
    (i : Dummy.Label) : (X G i s : Int) = hit (i.val+1) (rank G s) := by
  unfold X hit
  simp only [rank_spec shift hs i]
  split <;> rfl

theorem X_sum {G : Family} (shift : Shifted G) {a b c d : Slot} (h : Good a b c d)
    (i : Dummy.Label) :
    (total [a,b,c,d] (X G i) : Int) = (ranks G a b c d).x (i.val+1) := by
  simp only [total,Int.natCast_add,X_hit shift h.va,X_hit shift h.vb,X_hit shift h.vc,
    X_hit shift h.vd,ranks,Ranks.x]
  omega

theorem middle_split {G : Family} (shift : Shifted G) {l : Part}
    (good : ∀ a ∈ l, Valid Trace.tail a) :
    total l (middle G) + total l (X G 3) = total l (X G 0) := by
  rw [← add]
  apply Sampling.congr
  intro a ha
  have v := good a ha
  have imply : G (3::a.seven) = true → G (0::a.seven) = true := by
    intro g
    apply (rank_spec shift v 0).mp
    have r := (rank_spec shift v 3).mpr g
    exact Nat.le_trans (by decide : (0 : Dummy.Label).val + 1 ≤ (3 : Dummy.Label).val + 1) r
  change (if G (0::a.seven) && !(G (3::a.seven)) then 1 else 0) +
    (if G (3::a.seven) then 1 else 0) = (if G (0::a.seven) then 1 else 0)
  cases hg : G (3::a.seven) <;> cases hf : G (0::a.seven) <;> simp_all

theorem local_below {G : Family} (shift : Shifted G) (nf : NoFour G)
    {a b c d : Slot} (h : Good a b c d) :
    (aggregate G [[a,b,c,d]]).Below (top (ranks G a b c d)) := by
  have Xs := X_sum shift h
  have mid : (total [a,b,c,d] (middle G) : Int) =
      (ranks G a b c d).x 1 - (ranks G a b c d).x 4 := by
    have eq := middle_split shift (l:=[a,b,c,d]) (by
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true, and_true]
      exact ⟨h.va,h.vb,h.vc,h.vd⟩)
    have h1 : (total [a,b,c,d] (X G 0) : Int) = (ranks G a b c d).x 1 := Xs 0
    have h4 : (total [a,b,c,d] (X G 3) : Int) = (ranks G a b c d).x 4 := Xs 3
    omega
  have t : ∀ f : Slot → Nat, times [[a,b,c,d]] f = total [a,b,c,d] f := fun _ => rfl
  have s : ∀ f : Slot → Nat, (second [[a,b,c,d]] f : Int) =
      (total [a,b,c,d] f : Int)*((total [a,b,c,d] f : Int)-1) := fun f => fact_cast _
  constructor
  · rfl
  · exact Xs 0
  · exact Xs 1
  · exact Xs 2
  · exact Xs 3
  · exact Xs 4
  · simp only [aggregate,top,s,Xs]
    rfl
  · simp only [aggregate,top,s,mid]
  · exact all_caps shift nf h 0 1 2 3 4 (by decide)
      (by simp [Dummy.Apart4,Dummy.Apart])
  · exact all_caps shift nf h 0 2 1 3 4 (by decide)
      (by simp [Dummy.Apart4,Dummy.Apart])
  · exact all_caps shift nf h 0 3 1 2 4 (by decide)
      (by simp [Dummy.Apart4,Dummy.Apart])
  · exact all_caps shift nf h 0 4 1 2 3 (by decide)
      (by simp [Dummy.Apart4,Dummy.Apart])
  · exact all_caps shift nf h 1 2 0 3 4 (by decide)
      (by simp [Dummy.Apart4,Dummy.Apart])
  · exact all_caps shift nf h 1 3 0 2 4 (by decide)
      (by simp [Dummy.Apart4,Dummy.Apart])
  · exact all_caps shift nf h 1 4 0 2 3 (by decide)
      (by simp [Dummy.Apart4,Dummy.Apart])
  · exact all_caps shift nf h 2 3 0 1 4 (by decide)
      (by simp [Dummy.Apart4,Dummy.Apart])
  · exact all_caps shift nf h 2 4 0 1 3 (by decide)
      (by simp [Dummy.Apart4,Dummy.Apart])
  · exact all_caps shift nf h 3 4 0 1 2 (by decide)
      (by simp [Dummy.Apart4,Dummy.Apart])
  · have hl := Trace.large_bound G
    simp only [aggregate,top,List.length_cons,List.length_nil]
    omega

theorem aggregate_perm (G : Family) {a b : Part} (perm : a.Perm b) :
    aggregate G [a] = aggregate G [b] := by
  simp only [aggregate, times, second, total, perm_total perm, List.length_cons,List.length_nil]

/-- Sort the four slots while retaining each pairing with its own
dropped set. Only the order changes, so all observed counts agree. -/
theorem single_sample {G : Family} (shift : Shifted G) (nf : NoFour G)
    (l : Part) (hl : l ∈ population) :
    ∃ t, Stats.Sample t ∧ (aggregate G [l]).Below t := by
  let le := fun a b => decide (rank G a ≤ rank G b)
  have sorted := List.pairwise_mergeSort (le:=le)
    (by intro a b c; simp [le]; omega) (by intro a b; simp [le]; omega) l
  have perm := List.mergeSort_perm l le
  obtain ⟨len,good,pw⟩ := valid 4 Trace.tail hl
  have len' := perm.length_eq.trans len
  have pw' := perm.symm.pairwise pw (fun h => Witness.symD h)
  have good' : ∀ s ∈ l.mergeSort le, Valid Trace.tail s := fun s hs => good s (perm.subset hs)
  rw [aggregate_perm G perm.symm]
  generalize l.mergeSort le = m at sorted len' pw' good' ⊢
  rcases m with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | e⟩⟩⟩⟩ <;> simp at len'
  simp only [List.pairwise_cons,List.forall_mem_cons,le,decide_eq_true_eq] at sorted pw' good'
  have data : Good a b c d :=
    ⟨good'.1,good'.2.1,good'.2.2.1,good'.2.2.2.1,
     pw'.1.1,pw'.1.2.1,pw'.1.2.2.1,pw'.2.1.1,pw'.2.1.2.1,pw'.2.2.1.1⟩
  have ok := allowed shift nf data sorted.1.1 sorted.2.1.1 sorted.2.2.1.1
  exact ⟨_,.one _ ok,local_below shift nf data⟩

theorem whole_sample {G : Family} (shift : Shifted G) (nf : NoFour G) :
    ∃ t, Stats.Sample t ∧ (aggregate G population).Below t := by
  suffices aux : ∀ L : List Part, 0 < L.length → L ⊆ population →
      ∃ t, Stats.Sample t ∧ (aggregate G L).Below t from aux _ nonempty (fun _ h => h)
  intro L
  induction L with
  | nil => simp
  | cons l L ih =>
    intro _ sub
    obtain ⟨s,hs,rs⟩ := single_sample shift nf l (sub (by simp))
    cases L with
    | nil => exact ⟨s,hs,rs⟩
    | cons l' L' =>
      obtain ⟨u,hu,ru⟩ := ih (by simp) (fun _ h => sub (List.mem_cons_of_mem _ h))
      refine ⟨_,.join hs hu,?_⟩
      rw [show l::l'::L' = [l] ++ (l'::L') by rfl,append]
      exact plus_below rs ru

theorem exact_aux (G : Family) (L : List Part)
    (u7 : ∀ P : Family,
      1184040*total L (fun l => total l (fun s => if P s.seven then 1 else 0)) =
      4*L.length*((picks Trace.tail 7).filter P).length)
    (u6 : ∀ P : Family,
      376740*total L (fun l => total l (fun s => if P s.six then 1 else 0)) =
      4*L.length*((picks Trace.tail 6).filter P).length) : Trace.Marginals G (aggregate G L) := by
  have sx : ∀ i : Dummy.Label, 1184040*(times L (X G i) : Int) =
      4*(L.length : Int)*(Trace.single G (Dummy.centre i) : Int) := by
    intro i
    have h := congrArg Int.ofNat (u7 (fun a => G (Dummy.centre i :: a)))
    simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at h
    simp only [times,Trace.single,Trace.sectionCount,List.cons_append,List.nil_append]
    exact h
  have sy : ∀ i j : Dummy.Label, 376740*(times L (Y G i j) : Int) =
      4*(L.length : Int)*(Trace.pair G (Dummy.centre i) (Dummy.centre j) : Int) := by
    intro i j
    have h := congrArg Int.ofNat (u6 (fun a => G (Dummy.centre i :: Dummy.centre j :: a)))
    simp only [Int.ofNat_eq_natCast,Int.natCast_mul] at h
    simp only [times,Trace.pair,Trace.sectionCount,List.cons_append,List.nil_append]
    exact h
  exact ⟨sx 0,sx 1,sx 2,sx 3,sx 4,sy 0 1,sy 0 2,sy 0 3,sy 0 4,sy 1 2,sy 1 3,sy 1 4,sy 2 3,sy 2 4,sy 3 4,rfl⟩

theorem exact_marginals (G : Family) : Trace.Marginals G (aggregate G population) :=
  exact_aux G population uniform_seven uniform_six

end EMC.Draw
#print axioms EMC.Draw.local_below
#print axioms EMC.Draw.whole_sample
#print axioms EMC.Draw.exact_marginals


/-! ## Gram.lean -/

namespace EMC.Gram
open Sampling
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/- Integer Gram certificate for the upper nonconstant eigenvalue.
The six columns have positive integer weights. No diagonalization
is assumed. The kernel checks the inner products in all eight cases. -/
def v0 (x : Nat) : Int := ([-7,-3,1,5,9,13,17,21] : List Int)[x]?.getD 0
def v1 (x : Nat) : Int := ([-147,87,-4,-108,87,893,2622,5586] : List Int)[x]?.getD 0
def v2 (x : Nat) : Int := ([49,-51,49,-19,-117,399,2679,8379] : List Int)[x]?.getD 0
def v3 (x : Nat) : Int := ([-735,1065,-1735,3009,-4437,-4845,130815,712215] : List Int)[x]?.getD 0
def v4 (x : Nat) : Int := ([735,-1335,2920,-7752,25092,-96900,348840,5697720] : List Int)[x]?.getD 0
def v5 (x : Nat) : Int := ([-7,15,-40,136,-612,3876,-38760,813960] : List Int)[x]?.getD 0
def H (i j : Nat) : Int :=
  567748402416 * (v0 i * v0 j) +
  26946193536 * (v1 i * v1 j) +
  314410225584 * (v2 i * v2 j) +
  955644976 * (v3 i * v3 j) +
  189063511 * (v4 i * v4 j) +
  77973317175 * (v5 i * v5 j)

inductive Color where
  | both | fst | snd | neither
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr
open Color

def left : Color → Nat
  | both | fst => 1
  | _ => 0
def right : Color → Nat
  | both | snd => 1
  | _ => 0

def eval : List Color → Nat → Nat → Nat → Int
  | _, 0, i, j => H i j
  | [], _+1, _, _ => 0
  | c::cs, k+1, i, j =>
    eval cs (k+1) i j + eval cs k (i+left c) (j+right c)

def blocks (t : Nat) := List.replicate t both ++ List.replicate (7-t) fst ++
  List.replicate (7-t) snd ++ List.replicate (14+t) neither

def kernelValue (t : Nat) : Int :=
  807060766512 * (9*116280 + (if t=7 then 116280*1184040 else 0) -
    (if t=0 then 10*1184040 else 0))

theorem gram_evaluation : ∀ t : Fin 8, eval (blocks t.val) 7 0 0 = kernelValue t.val := by
  decide +kernel

end EMC.Gram
#print axioms EMC.Gram.gram_evaluation


/-! ## Inner.lean -/

namespace EMC.Gram
open Sampling Color
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def Z {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x::xs, f => f x + Z xs f

variable {α β : Type}

theorem zappend (xs ys : List α) (f : α → Int) :
    Z (xs++ys) f = Z xs f + Z ys f := by
  induction xs with
  | nil => simp [Z]
  | cons _ _ ih => simp only [List.cons_append,Z,ih,Int.add_assoc]

theorem zmap (xs : List α) (g : α → β) (f : β → Int) :
    Z (xs.map g) f = Z xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,Z,ih]

theorem zcongr (xs : List α) {f g : α → Int} (h : ∀ x ∈ xs, f x = g x) :
    Z xs f = Z xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Z,Z,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem eval_perm {l m : List Color} (p : l.Perm m) (k i j : Nat) :
    eval l k i j = eval m k i j := by
  induction p generalizing k i j with
  | nil => rfl
  | cons _ _ ih => cases k <;> simp only [eval,ih]
  | swap x y xs =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => simp only [eval]; omega
      | succ k =>
        simp only [eval]
        rw [show i + left y + left x = i + left x + left y by omega,
            show j + right y + right x = j + right x + right y by omega]
        omega
  | trans _ _ ih jh => exact (ih _ _ _).trans (jh _ _ _)

def color (a b : Edge) (x : Point) :=
  if inside a x then (if inside b x then both else fst)
  else (if inside b x then snd else neither)

def meet (a xs : Edge) := (xs.filter (inside a)).length

theorem eval_correct (a b xs : Edge) (k i j : Nat) :
    eval (xs.map (color a b)) k i j =
      Z (picks xs k) (fun u => H (i+meet a u) (j+meet b u)) := by
  induction xs generalizing k i j with
  | nil => cases k <;> simp [eval,picks,Z,meet]
  | cons x xs ih =>
    cases k with
    | zero => simp [eval,picks,Z,meet]
    | succ k =>
      rw [List.map_cons,eval,picks,zappend,zmap,ih,ih]
      apply congrArg (fun z => Z (picks xs (k+1)) (fun u => H (i+meet a u) (j+meet b u)) + z)
      apply zcongr
      intro u _
      cases ha : inside a x <;> cases hb : inside b x <;>
        simp [meet,color,ha,hb,left,right,Nat.add_assoc,Nat.add_comm]

theorem color_counts (a b xs : Edge) :
    let cs := xs.map (color a b)
    cs.count both = meet b (xs.filter (inside a)) ∧
    cs.count both + cs.count fst = meet a xs ∧
    cs.count both + cs.count snd = meet b xs ∧
    cs.count both + cs.count fst + cs.count snd + cs.count neither = xs.length := by
  induction xs with
  | nil => simp [meet]
  | cons x xs ih =>
    simp only [meet] at ih
    cases ha : inside a x <;> cases hb : inside b x <;>
      simp only [List.map_cons,List.count_cons,meet,List.filter_cons,List.length_cons] <;>
      simp [color,ha,hb] at * <;> omega

def U := picks Trace.tail 7

theorem selected {a : Edge} (ha : a ∈ U) : Trace.tail.filter (inside a) = a :=
  image_eq (by decide +kernel) (Witness.sub_free ha) _ (by simp [inside])

theorem color_perm {a b : Edge} (ha : a ∈ U) (hb : b ∈ U) :
    (Trace.tail.map (color a b)).Perm (blocks (meet b a)) := by
  have c := color_counts a b Trace.tail
  have la := Witness.length_free ha
  have lb := Witness.length_free hb
  simp only [meet,selected ha,selected hb,la,lb,show Trace.tail.length = 28 by decide] at c
  apply List.perm_iff_count.mpr
  intro v
  cases v <;> simp [blocks,List.count_replicate,meet] <;> omega

theorem full_overlap {a b : Edge} (ha : a ∈ U) (hb : b ∈ U) :
    meet b a = 7 ↔ a = b := by
  have la := Witness.length_free ha
  have lb := Witness.length_free hb
  have nd : Trace.tail.Nodup := by decide +kernel
  constructor
  · intro h
    have eq : a.filter (inside b) = a := List.Sublist.eq_of_length List.filter_sublist (h.trans la.symm)
    have sub : a.Sublist (Trace.tail.filter (inside b)) :=
      List.sublist_filter_iff.mpr ⟨a,Witness.sub_free ha,eq.symm⟩
    rw [selected hb] at sub
    exact sub.eq_of_length (la.trans lb.symm)
  · rintro rfl
    unfold meet
    rw [List.filter_eq_self.mpr (by simp [inside]),la]

theorem no_overlap (a b : Edge) : meet b a = 0 ↔ disj a b = true := by
  rw [symm a b]
  simp [meet,disj,avoids,inside]

/-- Entrywise Gram identity for every pair of tail sevens. -/
theorem inner {a b : Edge} (ha : a ∈ U) (hb : b ∈ U) :
    Z U (fun e => H (meet a e) (meet b e)) =
      807060766512 * (9*116280 + (if a=b then 116280*1184040 else 0) -
        (if disj a b then 10*1184040 else 0)) := by
  have h := eval_correct a b Trace.tail 7 0 0
  simp only [Nat.zero_add] at h
  have le : meet b a < 8 := by
    have hl := List.length_filter_le (inside b) a
    have l := Witness.length_free ha
    unfold meet
    omega
  rw [U,← h,eval_perm (color_perm ha hb),gram_evaluation ⟨meet b a,le⟩]
  simp only [kernelValue,full_overlap ha hb,no_overlap]

end EMC.Gram
#print axioms EMC.Gram.inner


/-! ## Kneser.lean -/

namespace EMC.Gram
open Sampling
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {α β : Type}

theorem zconst (xs : List α) (c : Int) : Z xs (fun _ => c) = (xs.length : Int)*c := by
  induction xs with
  | nil => simp [Z]
  | cons _ _ ih => simp [Z,ih,Int.add_mul,Int.add_comm]

theorem zadd (xs : List α) (f g : α → Int) : Z xs (fun x => f x + g x) = Z xs f + Z xs g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [Z,Z,Z,ih]; omega

theorem zsub (xs : List α) (f g : α → Int) : Z xs (fun x => f x - g x) = Z xs f - Z xs g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [Z,Z,Z,ih]; omega

theorem zmul (xs : List α) (c : Int) (f : α → Int) : Z xs (fun x => c*f x) = c*Z xs f := by
  induction xs with
  | nil => simp [Z]
  | cons _ _ ih => rw [Z,Z,ih,Int.mul_add]

theorem zmul' (xs : List α) (c : Int) (f : α → Int) : Z xs (fun x => f x*c) = Z xs f*c := by
  induction xs with
  | nil => simp [Z]
  | cons _ _ ih => rw [Z,Z,ih,Int.add_mul]

theorem zswap (xs : List α) (ys : List β) (f : α → β → Int) :
    Z xs (fun x => Z ys (f x)) = Z ys (fun y => Z xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [Z,zconst]
  | cons _ _ ih => rw [Z,ih]; simp only [Z,zadd]

theorem znonneg (xs : List α) {f : α → Int} (h : ∀ a ∈ xs, 0 ≤ f a) : 0 ≤ Z xs f := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih => exact Int.add_nonneg (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem square (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hh : 0 ≤ -x := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg hh hh

theorem sos (A : List Edge) (e : Edge) :
    0 ≤ Z A (fun a => Z A (fun b => H (meet a e) (meet b e))) := by
  simp only [H,zadd,zmul,zmul']
  have q0 := square (Z A (fun a => v0 (meet a e)))
  have q1 := square (Z A (fun a => v1 (meet a e)))
  have q2 := square (Z A (fun a => v2 (meet a e)))
  have q3 := square (Z A (fun a => v3 (meet a e)))
  have q4 := square (Z A (fun a => v4 (meet a e)))
  have q5 := square (Z A (fun a => v5 (meet a e)))
  omega

theorem psd (A : List Edge) :
    0 ≤ Z A (fun a => Z A (fun b => Z U (fun e => H (meet a e) (meet b e)))) := by
  have eq : ∀ a, Z A (fun b => Z U (fun e => H (meet a e) (meet b e))) =
      Z U (fun e => Z A (fun b => H (meet a e) (meet b e))) :=
    fun a => zswap A U (fun b e => H (meet a e) (meet b e))
  simp only [eq]
  rw [zswap A U (fun a e => Z A (fun b => H (meet a e) (meet b e)))]
  exact znonneg U fun e _ => sos A e

theorem zdiag {A : List Edge} {a : Edge} (nd : A.Nodup) (ha : a ∈ A) (c : Int) :
    Z A (fun b => if a=b then c else 0) = c := by
  induction A with
  | nil => simp at ha
  | cons y ys ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | h
    · have eq : Z ys (fun b => if a=b then c else 0) = Z ys (fun _ => 0) := by
        apply zcongr
        intro b hb
        have hne : a ≠ b := by intro e; subst b; exact hn hb
        simp [hne]
      rw [Z,eq,zconst]
      simp
    · have hne : a ≠ y := by intro e; subst y; exact hn h
      rw [Z,ih hs h]
      simp [hne]

theorem zcount (xs : List α) (p : α → Bool) (c : Int) :
    Z xs (fun x => if p x then c else 0) = ((xs.filter p).length : Int)*c := by
  induction xs with
  | nil => simp [Z]
  | cons x xs ih => cases h : p x <;> simp [Z,ih,h,Int.add_mul,Int.add_comm]

theorem zcast (xs : List α) (f : α → Nat) :
    Z xs (fun x => (f x : Int)) = (total xs f : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Z,total,ih,Int.natCast_add]

def ordered (A : List Edge) := total A (fun a => (A.filter (disj a)).length)

/-- Upper bound on ordered disjoint pairs in any subfamily of the tail sevens.
This is the one-sided 1/10 estimate with both denominators cleared. -/
theorem kneser (A : List Edge) (nd : A.Nodup) (sub : A ⊆ U) :
    10*1184040*(ordered A : Int) ≤
      116280*1184040*(A.length : Int) + 9*116280*(A.length : Int)*(A.length : Int) := by
  have row : ∀ a ∈ A, Z A (fun b => Z U (fun e => H (meet a e) (meet b e))) =
      807060766512 * ((A.length : Int)*(9*116280) + 116280*1184040 -
        ((A.filter (disj a)).length : Int)*(10*1184040)) := by
    intro a ha
    rw [zcongr A (fun b hb => inner (sub ha) (sub hb))]
    rw [zmul,zsub,zadd,zconst,zdiag nd ha,zcount]
  have h := psd A
  rw [zcongr A row,zmul,zsub,zconst,zmul',zcast] at h
  unfold ordered
  rw [Int.mul_sub,Int.mul_add,← Int.mul_assoc _ _ (9*116280)] at h
  rw [Int.mul_assoc (9*116280)]
  omega

end EMC.Gram
#print axioms EMC.Gram.kneser


/-! ## PairDraw.lean -/

namespace EMC.Draw
open Sampling
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def bit (P : Family) (a : Edge) : Nat := if P a then 1 else 0
def slotBit (P : Family) (s : Slot) := bit P s.seven

def pairMass (xs : Edge) (P : Family) :=
  total (picks xs 7) (fun a => bit P a * total (picks (rest xs a) 7) (bit P))

theorem pair_count (P : Family) : pairMass Trace.tail P = Gram.ordered (Gram.U.filter P) := by
  unfold Gram.ordered Gram.U pairMass
  rw [restricted]
  apply Sampling.congr
  intro a _
  rw [← neighbours, List.filter_filter, ← count]
  unfold bit
  cases h : P a with
  | false => simp
  | true =>
    simp only [↓reduceIte,Nat.one_mul]
    rw [restricted]
    apply Sampling.congr
    intro b _
    cases disj a b <;> cases P b <;> rfl

theorem rest_comm (xs a b : Edge) : rest (rest xs a) b = rest (rest xs b) a := by
  unfold rest
  rw [List.filter_filter,List.filter_filter]
  exact List.filter_congr (fun _ _ => Bool.and_comm _ _)

theorem swap_draw (xs : Edge) (f : Edge → Edge → Nat) :
    total (picks xs 7) (fun a => total (picks (rest xs a) 7) (f a)) =
    total (picks xs 7) (fun b => total (picks (rest xs b) 7) (fun a => f a b)) := by
  simp only [← neighbours,restricted]
  rw [interchange _ _ (fun a b => if disj a b then f a b else 0)]
  apply Sampling.congr
  intro b _
  apply Sampling.congr
  intro a _
  rw [symm a b]

theorem pair_regular {xs : Edge} (nd : xs.Nodup) (P : Family) :
    total (picks xs 7) (fun a => pairMass (rest xs a) P) =
    binom (xs.length-7-7) 7 * pairMass xs P := by
  unfold pairMass
  rw [swap_draw xs (fun a b => bit P b * total (picks (rest (rest xs a) b) 7) (bit P)), ← mul]
  apply Sampling.congr
  intro b hb
  have hn : (rest xs b).Nodup := nd.sublist List.filter_sublist
  have hl := rest_length nd (Witness.sub_free hb)
  have bl := Witness.length_free hb
  have eq : (rest xs b).length = xs.length-7 := by omega
  rw [mul]
  have inner : total (picks (rest xs b) 7)
      (fun a => total (picks (rest (rest xs a) b) 7) (bit P)) =
      binom (xs.length-7-7) 7 * total (picks (rest xs b) 7) (bit P) := by
    rw [← eq,← regular hn]
    apply Sampling.congr
    intro a _
    rw [rest_comm xs a b]
  rw [inner,Nat.mul_left_comm]

theorem first_moment (r : Nat) {xs : Edge} (nd : xs.Nodup) (P : Family) :
    times (draw r xs) (slotBit P) = copies r xs.length * (7 * total (picks xs 7) (bit P)) := by
  unfold times
  rw [marginal r nd,← mul _ 7]
  apply congrArg (fun z => copies r xs.length * z)
  apply Sampling.congr
  intro a ha
  change total (picks a 6) (fun _ => bit P a) = _
  rw [const,picks_length,Witness.length_free ha]
  rfl

theorem fact_one (k : Nat) : fact (1+k) = fact k + 2*k := by
  cases k with
  | zero => rfl
  | succ k =>
    unfold fact
    simp only [Nat.succ_sub_one,Nat.add_sub_cancel_left]
    grind

theorem add_fact (P : Family) (a b : Edge) (l : Part) :
    fact (total (Slot.mk a b :: l) (slotBit P)) =
      fact (total l (slotBit P)) + (2*bit P a)*total l (slotBit P) := by
  rw [total]
  change fact (bit P a + _) = _
  unfold bit
  cases P a <;> simp [fact_one]

def pairCopies : Nat → Nat → Nat
  | 0, _ => 0
  | r+1, n => 7*(pairCopies r (n-7)*binom (n-7-7) 7 + 14*copies r (n-7))

/-- Each ordered disjoint pair occurs equally often in distinct slots.
Induct on successive selections of a seven and one dropped point. -/
theorem second_moment (r : Nat) {xs : Edge} (nd : xs.Nodup) (P : Family) :
    second (draw r xs) (slotBit P) = pairCopies r xs.length * pairMass xs P := by
  induction r generalizing xs with
  | zero => simp [second,draw,total,fact,pairCopies]
  | succ r ih =>
    let u := pairCopies r (xs.length-7)
    let v := copies r (xs.length-7)
    have per : ∀ a ∈ picks xs 7,
        total ((picks a 6).flatMap fun b => (draw r (rest xs a)).map
          (fun l => Slot.mk a b :: l)) (fun l => fact (total l (slotBit P))) =
        7*(u*pairMass (rest xs a) P +
          (14*v)*(bit P a * total (picks (rest xs a) 7) (bit P))) := by
      intro a ha
      have hn : (rest xs a).Nodup := nd.sublist List.filter_sublist
      have hl := rest_length nd (Witness.sub_free ha)
      have al := Witness.length_free ha
      have eq : (rest xs a).length = xs.length-7 := by omega
      rw [total_flat]
      have m1 := first_moment r hn P
      have m2 := ih hn
      unfold times at m1
      unfold second at m2
      rw [eq] at m1 m2
      simp only [Witness.total_map,add_fact,add,mul,m1,m2]
      simp only [const,picks_length,al,show binom 7 6 = 7 by decide]
      unfold u v
      grind only
    unfold second
    rw [draw,total_flat,Sampling.congr _ per,mul,add,mul,mul,pair_regular nd]
    change 7*(u*(binom (xs.length-7-7) 7 * pairMass xs P) + 14*v*pairMass xs P) = _
    rw [pairCopies,Nat.mul_assoc 7,Nat.add_mul,Nat.mul_assoc (pairCopies _ _)]

end EMC.Draw
#print axioms EMC.Draw.pair_count
#print axioms EMC.Draw.second_moment


/-! ## Spectral.lean -/

namespace EMC.Draw
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem scale (a b : Int) (h : 10*1184040*b ≤ 116280*1184040*a + 9*116280*a*a) :
    Stats.Moment 1134516552487718400 (3832696707840*a) (98882784*b) := by
  unfold Stats.Moment
  simp only [Int.mul_assoc] at h ⊢
  rw [Int.mul_left_comm a 3832696707840 a]
  omega

/-- The factorial moment bound for an arbitrary Boolean class of tail
sevens. The constants count the full experiment, single occurrences
of one seven and ordered double occurrences of one disjoint pair. -/
theorem spectral (P : Family) :
    Stats.Moment population.length (times population (slotBit P)) (second population (slotBit P)) := by
  have hn : Trace.tail.Nodup := by decide +kernel
  have nd : (Gram.U.filter P).Nodup := (picks_nodup hn 7).sublist List.filter_sublist
  have upper := Gram.kneser (Gram.U.filter P) nd List.filter_sublist.subset
  have t1 : times population (slotBit P) = 3832696707840*(Gram.U.filter P).length := by
    rw [population,first_moment 4 hn,← Nat.mul_assoc]
    have coeff : copies 4 Trace.tail.length * 7 = 3832696707840 := by decide +kernel
    rw [coeff]
    exact congrArg (fun z => 3832696707840*z) (count Gram.U P)
  have t2 : second population (slotBit P) = 98882784*Gram.ordered (Gram.U.filter P) := by
    rw [population,second_moment 4 hn,pair_count]
    rw [show pairCopies 4 Trace.tail.length = 98882784 by decide +kernel]
  rw [size_population,show ways 4 28 = 1134516552487718400 by decide +kernel,t1,t2,
    Int.natCast_mul,Int.natCast_mul]
  exact scale _ _ upper

end EMC.Draw

#print axioms EMC.Draw.spectral


/-! ## Swap.lean -/

namespace EMC.Move
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def flip (i j x : Point) := if x=i then j else if x=j then i else x
def acted (i j : Point) (a : Edge) := points.filter fun x => decide (flip i j x ∈ a)
def relabel (i j : Point) (F : Family) : Family := fun a => F (acted i j a)
def renameMask (i j : Point) (T : Mask) : Mask := fun x => T (flip i j x)
def down (i j : Point) (a : Edge) := i ∈ a ∧ j ∉ a
def up (i j : Point) (a : Edge) := j ∈ a ∧ i ∉ a
instance (i j : Point) (a : Edge) : Decidable (down i j a) := by unfold down; infer_instance
instance (i j : Point) (a : Edge) : Decidable (up i j a) := by unfold up; infer_instance

def compress (i j : Point) (F : Family) : Family := fun a =>
  if down i j a then F a || F (acted i j a)
  else if up i j a then F a && F (acted i j a) else F a

theorem flip_i (i j : Point) : flip i j i = j := by simp [flip]
theorem flip_j (i j : Point) : flip i j j = i := by
  by_cases h : j=i <;> simp [flip,h]
theorem invol (i j x : Point) : flip i j (flip i j x) = x := by
  by_cases h : x=i
  · subst x; rw [flip_i,flip_j]
  by_cases k : x=j
  · subst x; rw [flip_j,flip_i]
  simp [flip,h,k]
theorem mem_action (i j x : Point) (a : Edge) : x ∈ acted i j a ↔ flip i j x ∈ a := by
  simp [acted,points]
theorem nd_points : points.Nodup := List.nodup_finRange _

theorem acted_perm (i j : Point) {a : Edge} (nd : a.Nodup) :
    (acted i j a).Perm (a.map (flip i j)) := by
  apply (List.perm_ext_iff_of_nodup (nd_points.sublist List.filter_sublist)
    (List.Pairwise.map (flip i j) (fun u v h eq => h (by
      have hh := congrArg (flip i j) eq
      simpa only [invol] using hh)) nd)).mpr
  intro x
  change x ∈ acted i j a ↔ _
  rw [mem_action,List.mem_map]
  exact ⟨fun h => ⟨_,h,invol _ _ _⟩,by rintro ⟨u,hu,rfl⟩; rw [invol]; exact hu⟩

theorem edge_nd {a : Edge} (ha : a ∈ allEdges) : a.Nodup :=
  nd_points.sublist (Witness.sub_free ha)
theorem action_edge (i j : Point) {a : Edge} (ha : a ∈ allEdges) : acted i j a ∈ allEdges := by
  apply (mem_picks _ _ _).mpr
  exact ⟨List.filter_sublist,by rw [(acted_perm i j (edge_nd ha)).length_eq,
    List.length_map,Witness.length_free ha]⟩

theorem action_invol (i j : Point) {a : Edge} (ha : a ∈ allEdges) :
    acted i j (acted i j a) = a := by
  apply image_eq nd_points (Witness.sub_free ha)
  intro x _
  rw [decide_eq_true_eq,mem_action,invol]

theorem action_sep (i j : Point) {a b : Edge} (ab : DisjointEdges a b) :
    DisjointEdges (acted i j a) (acted i j b) :=
  fun _ hx hy => ab _ ((mem_action _ _ _ _).mp hx) ((mem_action _ _ _ _).mp hy)

theorem action_fixed (i j : Point) {a : Edge} (ha : a ∈ allEdges) (hi : i ∉ a) (hj : j ∉ a) :
    acted i j a = a := by
  apply image_eq nd_points (Witness.sub_free ha)
  intro x _
  rw [decide_eq_true_eq]
  unfold flip
  split
  · subst x; simp [hi,hj]
  split
  · subst x; simp [hi,hj]
  rfl

theorem action_perm (i j : Point) : (allEdges.map (acted i j)).Perm allEdges := by
  have hn : (allEdges.map (acted i j)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ allEdges_nodup
    intro a b ha hb ne eq
    have he := congrArg (acted i j) eq
    rw [action_invol i j ha,action_invol i j hb] at he
    exact ne he
  apply (List.perm_ext_iff_of_nodup hn allEdges_nodup).mpr
  intro a
  rw [List.mem_map]
  exact ⟨by rintro ⟨b,hb,rfl⟩; exact action_edge i j hb,
    fun h => ⟨_,action_edge i j h,action_invol i j h⟩⟩

theorem action_total (i j : Point) (f : Edge → Nat) :
    total allEdges (fun a => f (acted i j a)) = total allEdges f := by
  rw [← Witness.total_map,perm_total (action_perm i j)]

theorem relabel_free (i j : Point) {F : Family} (nf : NoFour F) :
    NoFour (relabel i j F) := by
  intro a b c d ma mb mc md ab ac ad bc bd cd
  exact nf _ _ _ _ ⟨action_edge i j ma.1,ma.2⟩ ⟨action_edge i j mb.1,mb.2⟩
    ⟨action_edge i j mc.1,mc.2⟩ ⟨action_edge i j md.1,md.2⟩ (action_sep i j ab)
    (action_sep i j ac) (action_sep i j ad) (action_sep i j bc) (action_sep i j bd) (action_sep i j cd)

theorem relabel_size (i j : Point) (F : Family) : card (relabel i j F) = card F := by
  unfold card
  rw [← count,← count]
  exact action_total i j (fun a => if F a then 1 else 0)

theorem mask_size (i j : Point) (T : Mask) : maskSize (renameMask i j T) = maskSize T := by
  have h := acted_perm i j nd_points
  have hp : acted i j points = points := by
    apply List.filter_eq_self.mpr
    simp [points]
  rw [hp] at h
  have hh := (h.symm.filter T).length_eq
  rw [List.filter_map,List.length_map] at hh
  exact hh

theorem avoid_action (i j : Point) (T : Mask) {a : Edge} (ha : a ∈ allEdges) :
    avoids T (acted i j a) = avoids (renameMask i j T) a := by
  unfold avoids
  rw [(acted_perm i j (edge_nd ha)).all_eq,List.all_map]
  rfl

theorem relabel_misses (i j : Point) (F : Family) (T : Mask) :
    misses (relabel i j F) (renameMask i j T) = misses F T := by
  unfold misses card
  rw [← count,← count,← action_total i j (fun a => if F a && avoids T a then 1 else 0)]
  apply Sampling.congr
  intro a ha
  rw [avoid_action i j T ha]
  rfl

theorem covered_rename (i j : Point) {F : Family} (h : Covered (relabel i j F)) : Covered F := by
  obtain ⟨T,ht,c⟩ := h
  refine ⟨renameMask i j T,(mask_size i j T).trans ht,?_⟩
  intro a ha fa
  have g : relabel i j F (acted i j a) = true := by rw [relabel,action_invol i j ha]; exact fa
  have hh := c _ (action_edge i j ha) g
  rw [Star,avoid_action i j T ha] at hh
  exact hh

theorem exists_new {i j : Point} {F : Family} {a : Edge} (h : compress i j F a = true)
    (f : F a ≠ true) : down i j a ∧ F (acted i j a) = true := by
  unfold compress at h
  split at h
  · exact ⟨by assumption,by simpa [f] using h⟩
  · split at h <;> simp [f] at h

theorem unchanged {i j : Point} {F : Family} {a : Edge} (ha : a ∈ allEdges)
    (h : compress i j F a = true) (no : i ∉ a) : F (acted i j a) = true := by
  by_cases y : j ∈ a
  · simpa [compress,down,up,no,y] using ((show F a = true ∧ F (acted i j a) = true
      by simpa [compress,down,up,no,y] using h).2)
  rw [action_fixed i j ha no y]
  simpa [compress,down,up,no,y] using h

/-- If one edge was created, every other disjoint edge has an original
preimage under the same transposition. -/
theorem recover {i j : Point} {F : Family} {a b c d : Edge} (nf : NoFour F)
    (ma : Member (compress i j F) a) (mb : Member (compress i j F) b)
    (mc : Member (compress i j F) c) (md : Member (compress i j F) d)
    (ab : DisjointEdges a b) (ac : DisjointEdges a c) (ad : DisjointEdges a d)
    (bc : DisjointEdges b c) (bd : DisjointEdges b d) (cd : DisjointEdges c d) : F a = true := by
  apply Classical.byContradiction
  intro h
  obtain ⟨⟨ia,_⟩,fa⟩ := exists_new ma.2 h
  exact nf _ _ _ _ ⟨action_edge i j ma.1,fa⟩
    ⟨action_edge i j mb.1,unchanged mb.1 mb.2 (ab i ia)⟩
    ⟨action_edge i j mc.1,unchanged mc.1 mc.2 (ac i ia)⟩
    ⟨action_edge i j md.1,unchanged md.1 md.2 (ad i ia)⟩
    (action_sep _ _ ab) (action_sep _ _ ac) (action_sep _ _ ad)
    (action_sep _ _ bc) (action_sep _ _ bd) (action_sep _ _ cd)

theorem compress_free (i j : Point) {F : Family} (nf : NoFour F) : NoFour (compress i j F) := by
  intro a b c d ma mb mc md ab ac ad bc bd cd
  exact nf a b c d ⟨ma.1,recover nf ma mb mc md ab ac ad bc bd cd⟩
    ⟨mb.1,recover nf mb ma mc md (Witness.symD ab) bc bd ac ad cd⟩
    ⟨mc.1,recover nf mc ma mb md (Witness.symD ac) (Witness.symD bc) cd ab ad bd⟩
    ⟨md.1,recover nf md ma mb mc (Witness.symD ad) (Witness.symD bd) (Witness.symD cd) ab ac bc⟩
    ab ac ad bc bd cd

end EMC.Move
#print axioms EMC.Move.compress_free


/-! ## Weight.lean -/

namespace EMC.Move
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def mass (a : Edge) := total a Fin.val
def score (F : Family) (w : Edge → Nat) (a : Edge) := if F a then w a else 0
def energy (F : Family) := total allEdges (score F mass)
def missCost (a : Edge) := if avoids (first 5) a then 1 else 0

theorem flip_mass {i j : Point} {a : Edge} (nd : a.Nodup) (ij : i.val < j.val)
    (h : up i j a) : mass (acted i j a) < mass a := by
  have p := List.perm_cons_erase h.1
  unfold mass
  rw [perm_total (acted_perm i j nd),perm_total (p.map (flip i j)),perm_total p,
    List.map_cons,total,total,flip_j,Witness.total_map]
  have eq : total (a.erase j) (fun x => (flip i j x).val) = total (a.erase j) Fin.val := by
    apply Sampling.congr
    intro x hx
    obtain ⟨ne,mem⟩ := nd.mem_erase_iff.mp hx
    have xi : x ≠ i := fun e => h.2 (e ▸ mem)
    simp [flip,ne,xi]
  rw [eq]
  omega

theorem miss_mono {i j : Point} {a : Edge} (ij : i.val < j.val) (h : up i j a) :
    missCost (acted i j a) ≤ missCost a := by
  have imp : avoids (first 5) (acted i j a) = true → avoids (first 5) a = true := by
    intro hv
    apply List.all_eq_true.mpr
    intro x hx
    have hm : flip i j x ∈ acted i j a := (mem_action _ _ _ _).mpr (by rw [invol];exact hx)
    have hit := List.all_eq_true.mp hv _ hm
    have xi : x ≠ i := fun e => h.2 (e ▸ hx)
    by_cases xj : x=j
    · subst x
      rw [flip_j] at hit
      simp [first] at hit ⊢
      omega
    · simpa only [flip,xi,xj,↓reduceIte] using hit
  unfold missCost
  split <;> split <;> first | omega | contradiction | exact False.elim (by apply ‹avoids (first 5) a ≠ true›; exact imp (by assumption))

def double (i j : Point) (F : Family) (w : Edge → Nat) (a : Edge) :=
  score F w a + score F w (acted i j a)

theorem doubled (i j : Point) (F : Family) (w : Edge → Nat) :
    total allEdges (double i j F w) = total allEdges (score F w) + total allEdges (score F w) := by
  unfold double
  rw [add,action_total]

theorem swap_flags (i j : Point) (a : Edge) :
    (down i j (acted i j a) ↔ up i j a) ∧ (up i j (acted i j a) ↔ down i j a) := by
  simp [down,up,mem_action,flip_i,flip_j]

theorem double_le {i j : Point} {F : Family} {w : Edge → Nat}
    (hw : ∀ a ∈ allEdges, up i j a → w (acted i j a) ≤ w a)
    (a : Edge) (ha : a ∈ allEdges) :
    double i j (compress i j F) w a ≤ double i j F w a := by
  have h1 := hw a ha
  have h2 := hw _ (action_edge i j ha)
  rw [action_invol i j ha,(swap_flags i j a).2] at h2
  have excl : ¬ (up i j a ∧ down i j a) := fun h => h.1.2 h.2.1
  simp only [double,score,compress,(swap_flags i j a).1,(swap_flags i j a).2,action_invol i j ha]
  by_cases d : down i j a <;> by_cases u : up i j a <;>
    by_cases ha' : F a = true <;> by_cases hb : F (acted i j a) = true <;> simp_all <;> omega

theorem score_le {i j : Point} {F : Family} {w : Edge → Nat}
    (hw : ∀ a ∈ allEdges, up i j a → w (acted i j a) ≤ w a) :
    total allEdges (score (compress i j F) w) ≤ total allEdges (score F w) := by
  have hh := mono allEdges (double_le (F:=F) hw)
  rw [doubled,doubled] at hh
  omega

theorem compress_size (i j : Point) (F : Family) : card (compress i j F) = card F := by
  let w := fun _ : Edge => (1 : Nat)
  have eq : total allEdges (double i j (compress i j F) w) = total allEdges (double i j F w) := by
    apply Sampling.congr
    intro a ha
    have excl : ¬ (up i j a ∧ down i j a) := fun h => h.1.2 h.2.1
    simp only [double,score,w,compress,(swap_flags i j a).1,(swap_flags i j a).2,action_invol i j ha]
    by_cases d : down i j a <;> by_cases u : up i j a <;>
      by_cases ha' : F a = true <;> by_cases hb : F (acted i j a) = true <;> simp_all
  rw [doubled,doubled] at eq
  have h : total allEdges (score (compress i j F) w) = total allEdges (score F w) := by omega
  unfold card
  rw [← count,← count]
  exact h

theorem missScore (F : Family) : misses F (first 5) = total allEdges (score F missCost) := by
  unfold misses card
  rw [← count]
  apply Sampling.congr
  intro a _
  unfold score missCost
  cases F a <;> simp

theorem compress_misses {i j : Point} (ij : i.val < j.val) (F : Family) :
    misses (compress i j F) (first 5) ≤ misses F (first 5) := by
  rw [missScore,missScore]
  exact score_le (fun _ _ h => miss_mono ij h)

theorem strict {α : Type} (xs : List α) {f g : α → Nat} (h : ∀ x ∈ xs, f x ≤ g x)
    {a : α} (ha : a ∈ xs) (lt : f a < g a) : total xs f < total xs g := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [total,total]
    have rest := fun y hy => h y (List.mem_cons_of_mem x hy)
    rcases List.mem_cons.mp ha with rfl | m
    · exact Nat.add_lt_add_of_lt_of_le lt (mono xs rest)
    · exact Nat.add_lt_add_of_le_of_lt (h x (by simp)) (ih rest m)

theorem lighter {i j : Point} (ij : i.val < j.val) {F : Family} {a : Edge} (ma : Member F a)
    (u : up i j a) (lack : F (acted i j a) ≠ true) :
    energy (compress i j F) < energy F := by
  have h : ∀ b ∈ allEdges, up i j b → mass (acted i j b) ≤ mass b :=
    fun _ hb hb' => Nat.le_of_lt (flip_mass (edge_nd hb) ij hb')
  have d : ¬down i j a := fun hd => u.2 hd.1
  have lt : double i j (compress i j F) mass a < double i j F mass a := by
    simp [double,score,compress,d,u,(swap_flags i j a).1,
      ma.2,action_invol i j ma.1,lack]
    exact flip_mass (edge_nd ma.1) ij u
  have agg := strict allEdges (double_le h) ma.1 lt
  rw [doubled,doubled] at agg
  unfold energy
  omega

end EMC.Move
#print axioms EMC.Move.lighter
#print axioms EMC.Move.compress_size


/-! ## Closed.lean -/

namespace EMC.Move
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def Closed (F : Family) (k : Nat) : Prop :=
  ∀ i j : Point, k ≤ i.val → i.val < j.val → ∀ a, Member F a → up i j a → F (acted i j a) = true

def sorted (a : Edge) := a.Pairwise fun x y => x.val < y.val
theorem sorted_edge {a : Edge} (ha : a ∈ allEdges) : sorted a :=
  List.Pairwise.sublist (Witness.sub_free ha)
    (show points.Pairwise (fun x y => x.val < y.val) by decide +kernel)

theorem change_head {F : Family} {k : Nat} (cl : Closed F k) (p a b : Edge) (x y : Point)
    (lo : k ≤ x.val) (le : x.val ≤ y.val) (ha : (p ++ (x::a)) ∈ allEdges)
    (hb : Member F (p ++ (y::b))) : Member F (p ++ (x::b)) := by
  by_cases eq : x=y
  · subst y; exact hb
  have lt : x.val < y.val := Nat.lt_of_le_of_ne le (fun h => eq (Fin.ext h))
  obtain ⟨sp,_,px⟩ := List.pairwise_append.mp (sorted_edge ha)
  obtain ⟨_,ys,py⟩ := List.pairwise_append.mp (sorted_edge hb.1)
  obtain ⟨yb,sb⟩ := List.pairwise_cons.mp ys
  have small : ∀ z ∈ p, z.val < x.val := fun z hz => px z hz x (by simp)
  have nox : x ∉ p ++ (y::b) := by
    intro h
    rcases List.mem_append.mp h with hp | h'
    · have := small x hp; omega
    · rcases List.mem_cons.mp h' with e | hx
      · exact eq e
      · have := yb x hx; omega
  have inc : up x y (p ++ (y::b)) := ⟨by simp,nox⟩
  have hnew : Member F (acted x y (p ++ (y::b))) :=
    ⟨action_edge x y hb.1,cl x y lo lt _ hb inc⟩
  have order : sorted (p ++ (x::b)) := by
    apply List.pairwise_append.mpr
    refine ⟨sp,List.pairwise_cons.mpr ⟨fun z hz => Nat.lt_trans lt (yb z hz),sb⟩,?_⟩
    intro z hz w hw
    rcases List.mem_cons.mp hw with rfl | m
    · exact small z hz
    · exact py z hz w (by simp [m])
  have fp : p.map (flip x y) = p := by
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    intro z hz
    have := small z hz
    have zx : z ≠ x := fun e => by subst z; omega
    have zy : z ≠ y := fun e => by subst z; omega
    simp [flip,zx,zy]
  have fb : b.map (flip x y) = b := by
    refine Eq.trans ?_ (List.map_id _)
    apply List.map_congr_left
    intro z hz
    have := yb z hz
    have zx : z ≠ x := fun e => by subst z; omega
    have zy : z ≠ y := fun e => by subst z; omega
    simp [flip,zx,zy]
  have perm := acted_perm x y (edge_nd hb.1)
  rw [List.map_append,List.map_cons,flip_j,fp,fb] at perm
  have same := List.Perm.eq_of_pairwise (fun _ _ _ _ h g => False.elim (Nat.lt_asymm h g))
    (sorted_edge hnew.1) order perm
  rw [same] at hnew
  exact hnew

theorem earlier_closed {F : Family} {k : Nat} (cl : Closed F k) (p a b : Edge)
    (lo : ∀ i ∈ a, k ≤ i.val) (ha : p ++ a ∈ allEdges)
    (hb : Member F (p ++ b)) (ear : Earlier a b) : F (p ++ a) = true := by
  induction a generalizing p b with
  | nil =>
    cases b with
    | nil => exact hb.2
    | cons => exact False.elim ear
  | cons x a ih =>
    cases b with
    | nil => exact False.elim ear
    | cons y b =>
      have h := change_head cl p a b x y (lo x (by simp)) ear.1 ha hb
      have hh := ih (p++[x]) b (fun i hi => lo i (by simp [hi]))
        (by simpa using ha) (by simpa using h) ear.2
      simpa using hh

theorem stable {F : Family} (cl : Closed F 0) : Shifted F :=
  fun a b ha hb e => earlier_closed cl [] a b (fun _ _ => Nat.zero_le _) ha hb e

/-- Well-founded minimization of an integer potential among reachable states. -/
theorem minimize {α : Type} (P : α → Prop) (w : α → Nat) (x : α) (h : P x) :
    ∃ y, P y ∧ ∀ z, P z → w y ≤ w z := by
  generalize hw : w x = n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases q : ∃ z, P z ∧ w z < n
    · obtain ⟨z,hz,lt⟩ := q
      exact ih _ lt z hz rfl
    · exact ⟨x,h,fun z hz => by
        have hn : ¬ w z < n := fun lt => q ⟨z,hz,lt⟩
        omega⟩

theorem terminal {k : Nat} {F : Family} (P : Family → Prop)
    (start : P F) (stay : ∀ G, P G → ∀ i j : Point, k ≤ i.val → i.val < j.val → P (compress i j G)) :
    ∃ G, P G ∧ Closed G k := by
  obtain ⟨G,hg,min⟩ := minimize P energy F start
  refine ⟨G,hg,?_⟩
  intro i j lo lt a ma upa
  apply Classical.byContradiction
  intro lack
  exact Nat.not_lt_of_le (min _ (stay G hg i j lo lt)) (lighter lt ma upa lack)

end EMC.Move
#print axioms EMC.Move.stable
#print axioms EMC.Move.terminal


/-! ## Normalize.lean -/

namespace EMC.Move
open Sampling
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem point_mem (x : Point) : x ∈ points := List.mem_finRange _

theorem hit_iff (T : Mask) (a : Edge) : Star T a = true ↔ ∃ x ∈ a, T x = true := by
  refine ⟨hit_point,?_⟩
  rintro ⟨x,hx,t⟩
  have hn : avoids T a ≠ true := by
    intro h
    have := List.all_eq_true.mp h x hx
    simp [t] at this
  simp [Star,hn]

theorem miss_zero (F : Family) (T : Mask) : misses F T = 0 ↔ Covers F T := by
  unfold misses card Covers Star
  rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
  simp [Bool.and_eq_true]

theorem outside {S T : Mask} (h : maskSize S = maskSize T) (ne : S ≠ T) :
    ∃ i, S i = true ∧ T i ≠ true := by
  apply Classical.byContradiction
  intro hn
  have sub : ∀ i ∈ points, S i = true → T i = true := by
    intro i _ hi
    apply Classical.byContradiction
    exact fun h => hn ⟨i,hi,h⟩
  exact ne (funext fun i => (compare_filters points S T sub).2.mp h i (point_mem i))

theorem moved_mask (i j : Point) (T : Mask) :
    acted i j (points.filter T) = points.filter (renameMask i j T) := by
  apply List.filter_congr
  intro x _
  simp [renameMask,points]

/-- Relabel the chosen set into an initial segment, preserving the
absence of a triple cover and the exact number of missed edges. -/
theorem normalize {F : Family} (nf : NoFour F) (nc : ¬Covered F)
    (T : Mask) (k : Nat) (size : maskSize T = maskSize (first k)) :
    ∃ G, NoFour G ∧ ¬Covered G ∧ card G = card F ∧ misses G (first k) = misses F T := by
  let P := fun S : Mask => maskSize S = maskSize T ∧
    ∃ G, NoFour G ∧ ¬Covered G ∧ card G = card F ∧ misses G S = misses F T
  obtain ⟨S,⟨hs,G,ng,cg,sz,mg⟩,minimal⟩ :=
    minimize P (fun S => mass (points.filter S)) T ⟨rfl,F,nf,nc,rfl,rfl⟩
  by_cases same : S = first k
  · subst S; exact ⟨G,ng,cg,sz,mg⟩
  obtain ⟨i,hi,si⟩ := outside (hs.trans size).symm (Ne.symm same)
  obtain ⟨j,sj,hj⟩ := outside (hs.trans size) same
  simp [first] at hi hj
  have upm : up i j (points.filter S) :=
    ⟨List.mem_filter.mpr ⟨point_mem j,sj⟩,fun h => si (List.mem_filter.mp h).2⟩
  have lt := flip_mass (nd_points.sublist List.filter_sublist)
    (show i.val < j.val by omega) upm
  rw [moved_mask] at lt
  have z : P (renameMask i j S) := ⟨(mask_size i j S).trans hs,_,relabel_free i j ng,
    fun h => cg (covered_rename i j h),(relabel_size i j G).trans sz,
    (relabel_misses i j G S).trans mg⟩
  exact False.elim (Nat.not_lt_of_le (minimal _ z) lt)

def plusPoint (T : Mask) (j : Point) : Mask := fun x => T x || decide (x=j)

theorem plus_size (T : Mask) (j : Point) (h : T j ≠ true) :
    maskSize (plusPoint T j) = maskSize T + 1 := by
  have nd : (j :: points.filter T).Nodup := List.nodup_cons.mpr
    ⟨fun m => h (List.mem_filter.mp m).2,nd_points.sublist List.filter_sublist⟩
  have perm : (points.filter (plusPoint T j)).Perm (j::points.filter T) := by
    apply (List.perm_ext_iff_of_nodup (nd_points.sublist List.filter_sublist) nd).mpr
    intro x
    simp [plusPoint,points,or_comm]
  exact perm.length_eq

theorem blocked {F : Family} {i j : Point} (nc : ¬Covered F) (cov : Covered (compress i j F)) :
    ∃ T : Mask, maskSize T = 4 ∧ Covers F T := by
  obtain ⟨T,sz,h⟩ := cov
  have rule : ∀ a ∈ allEdges, F a = true → Star T a = true ∨ j ∈ a := by
    intro a ha fa
    by_cases hj : j ∈ a
    · exact Or.inr hj
    · left; apply h a ha
      simp [compress,up,hj,fa]
  have nj : T j ≠ true := by
    intro tj
    apply nc
    refine ⟨T,sz,?_⟩
    intro a ha fa
    rcases rule a ha fa with ht | hj
    · exact ht
    · exact (hit_iff _ _).mpr ⟨j,hj,tj⟩
  refine ⟨plusPoint T j,by rw [plus_size T j nj,sz],?_⟩
  intro a ha fa
  apply (hit_iff _ _).mpr
  rcases rule a ha fa with ht | hj
  · obtain ⟨x,hx,tx⟩ := hit_point ht
    exact ⟨x,hx,by simp [plusPoint,tx]⟩
  · exact ⟨j,hj,by simp [plusPoint]⟩

end EMC.Move
#print axioms EMC.Move.normalize
#print axioms EMC.Move.blocked


/-! ## PrivateEdges.lean -/

namespace EMC.Move
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

abbrev Tip := Fin 4
def cp (i : Tip) : Point := ⟨i.val,by omega⟩
def minus (i : Tip) : Mask := fun x => decide (x.val < 4 ∧ x ≠ cp i)
def Sole (i : Tip) (a : Edge) : Prop := cp i ∈ a ∧ ∀ x ∈ a, x.val < 4 → x = cp i
def Private (F : Family) : Prop := ∀ i : Tip, ∃ a, Member F a ∧ Sole i a

theorem private_start {F : Family} (cov : Covers F (first 4)) (nc : ¬Covered F) : Private F := by
  intro i
  have sizes : ∀ j : Tip, maskSize (minus j) = 3 := by decide +kernel
  apply Classical.byContradiction
  intro hn
  apply nc
  refine ⟨minus i,sizes i,?_⟩
  intro a ha fa
  apply Classical.byContradiction
  intro miss
  have only : ∀ x ∈ a, x.val < 4 → x = cp i := by
    intro x hx small
    apply Classical.byContradiction
    intro ne
    exact miss ((hit_iff _ _).mpr ⟨x,hx,decide_eq_true ⟨small,ne⟩⟩)
  obtain ⟨x,hx,sm⟩ := hit_point (cov a ha fa)
  have he := only x hx (of_decide_eq_true sm)
  exact hn ⟨a,⟨ha,fa⟩,he ▸ hx,only⟩

theorem private_stays {F : Family} (h : Private F) {i j : Point}
    (lo : 4 ≤ i.val) (lt : i.val < j.val) : Private (compress i j F) := by
  intro t
  obtain ⟨a,⟨ha,fa⟩,mem,only⟩ := h t
  by_cases u : up i j a
  · have good : ∀ x : Point, x.val < 4 → flip i j x = x := by
      intro x hx
      simp [flip,show x ≠ i by intro e; subst x; omega,show x ≠ j by intro e; subst x; omega]
    refine ⟨acted i j a,⟨action_edge i j ha,?_⟩,?_,?_⟩
    · have d := (swap_flags i j a).1.mpr u
      simp [compress,d,action_invol i j ha,fa]
    · rw [mem_action,good _ t.isLt]
      exact mem
    · intro x hx small
      rw [mem_action,good _ small] at hx
      exact only x hx small
  · exact ⟨a,⟨ha,by simp [compress,u,fa]⟩,mem,only⟩

theorem cover_stays {F : Family} (cov : Covers F (first 4)) {i j : Point}
    (lt : i.val < j.val) : Covers (compress i j F) (first 4) := by
  intro a ha h
  by_cases m : F a = true
  · exact cov a ha m
  obtain ⟨⟨ia,ja⟩,fa⟩ := exists_new h m
  obtain ⟨x,hx,small⟩ := hit_point (cov _ (action_edge i j ha) fa)
  rw [mem_action] at hx
  apply (hit_iff _ _).mpr
  by_cases eq : x=j
  · subst x
    simp [first] at small
    exact ⟨i,ia,decide_eq_true (Nat.lt_trans lt small)⟩
  by_cases ei : x=i
  · subst x; exact ⟨i,ia,small⟩
  simp [flip,ei,eq] at hx
  exact ⟨x,hx,small⟩

def seven : Edge := [4,5,6,7,8,9,10]
def seed (i : Tip) := cp i :: seven

theorem seeds {F : Family} (p : Private F) (cl : Closed F 4) (i : Tip) :
    F (seed i) = true := by
  obtain ⟨a,⟨ha,fa⟩,mi,only⟩ := p i
  cases a with
  | nil => simp at mi
  | cons x xs =>
    have sort := List.pairwise_cons.mp (sorted_edge ha)
    have eq : x = cp i := by
      rcases List.mem_cons.mp mi with e | m
      · exact e.symm
      · exact only x (by simp) (Nat.lt_trans (sort.1 _ m) i.isLt)
    subst x
    have low : ∀ y ∈ xs, 4 ≤ y.val := by
      intro y hy
      have hyi : y ≠ cp i := fun h => by subst y; exact Nat.lt_irrefl _ (sort.1 _ hy)
      exact Nat.le_of_not_lt (fun lt => hyi (only y (by simp [hy]) lt))
    have valid : ∀ t : Tip, seed t ∈ allEdges := by
      simp only [allEdges,mem_picks]
      decide +kernel
    apply earlier_closed cl [cp i] seven xs (by decide +kernel) (valid i) ⟨ha,fa⟩
    have len := Witness.length_free ha
    have inc := rising_of_pairwise sort.2
    rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | ⟨g,_ | more⟩⟩⟩⟩⟩⟩⟩ <;> simp at len
    have l := low a (by simp)
    simp only [Rising] at inc
    simp [seven,Earlier]
    omega

end EMC.Move
#print axioms EMC.Move.seeds


/-! ## Clique.lean -/

namespace EMC.Move
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def inEleven (a : Edge) : Bool := a.all (first 11)
def Full (F : Family) : Prop := ∀ a ∈ allEdges, inEleven a = true → F a = true
def enlarge (F : Family) : Family := fun a => F a || inEleven a
def tips (a : Edge) := (a.filter (first 4)).length

theorem small_tail {a : Edge} (ha : a ∈ allEdges) (he : inEleven a = true) :
    (a.filter fun x => !(first 4 x)).Sublist seven := by
  let p := fun x : Point => decide (4 ≤ x.val ∧ x.val < 11)
  have heq : points.filter p = seven := by decide +kernel
  rw [← heq]
  apply List.sublist_filter_iff.mpr
  refine ⟨a,Witness.sub_free ha,?_⟩
  apply List.filter_congr
  intro x hx
  have sm : x.val < 11 := of_decide_eq_true (List.all_eq_true.mp he x hx)
  by_cases lt : x.val < 4
  · simp [p,first,lt,show ¬ 4 ≤ x.val by omega]
  · simp [p,first,lt,sm,show 4 ≤ x.val by omega]

theorem tip_pos {F : Family} (cov : Covers F (first 4)) {a : Edge}
    (m : Member (enlarge F) a) : 1 ≤ tips a := by
  have hh := m.2
  rw [enlarge,Bool.or_eq_true] at hh
  unfold tips
  rcases hh with fa | he
  · obtain ⟨x,hx,t⟩ := hit_point (cov a m.1 fa)
    have h : x ∈ a.filter (first 4) := List.mem_filter.mpr ⟨hx,t⟩
    exact List.length_pos_of_mem h
  · have hl := (small_tail m.1 he).length_le
    rw [show seven.length = 7 by rfl] at hl
    have cnt := complementary a (first 4)
    have len := Witness.length_free m.1
    omega

theorem original {F : Family} (p : Private F) (cl : Closed F 4)
    {a : Edge} (m : Member (enlarge F) a) (one : tips a = 1) : Member F a := by
  refine ⟨m.1,?_⟩
  have hh := m.2
  rw [enlarge,Bool.or_eq_true] at hh
  rcases hh with fa | he
  · exact fa
  have st := small_tail m.1 he
  have cnt := complementary a (first 4)
  have len := Witness.length_free m.1
  unfold tips at one
  have seq := st.eq_of_length (by rw [show seven.length = 7 by rfl]; omega)
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp one
  have mem : x ∈ a.filter (first 4) := by rw [hx]; simp
  have tx : x.val < 4 := of_decide_eq_true (List.mem_filter.mp mem).2
  have perm := List.filter_append_perm (first 4) a
  rw [hx,seq] at perm
  have ord : sorted ([x] ++ seven) := by
    have h : ∀ i : Tip, (seed i).Pairwise (fun a b => a.val < b.val) := by decide +kernel
    exact h ⟨x.val,tx⟩
  have eq := List.Perm.eq_of_pairwise (fun _ _ _ _ h g => False.elim (Nat.lt_asymm h g))
    ord (sorted_edge m.1) perm
  rw [← eq]
  exact seeds p cl ⟨x.val,tx⟩

theorem total_tips {a b c d : Edge} (ha : a ∈ allEdges) (hb : b ∈ allEdges)
    (hc : c ∈ allEdges) (hd : d ∈ allEdges)
    (ab : DisjointEdges a b) (ac : DisjointEdges a c) (ad : DisjointEdges a d)
    (bc : DisjointEdges b c) (bd : DisjointEdges b d) (cd : DisjointEdges c d) :
    tips a + tips b + tips c + tips d ≤ 4 := by
  have nd : (a ++ b ++ c ++ d).Nodup := by
    have f : ∀ x y : Edge, DisjointEdges x y → ∀ u ∈ x, ∀ v ∈ y, u ≠ v :=
      fun x y h u hu v hv eq => h u hu (eq ▸ hv)
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
      ⟨edge_nd ha,edge_nd hb,f _ _ ab⟩,edge_nd hc,?_⟩,edge_nd hd,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact f _ _ ac x h
      · exact f _ _ bc x h
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with m | m
        · exact f _ _ ad x m
        · exact f _ _ bd x m
      · exact f _ _ cd x h
  have sub : (a++b++c++d).filter (first 4) ⊆ points.filter (first 4) := by
    intro x hx
    exact List.mem_filter.mpr ⟨point_mem x,(List.mem_filter.mp hx).2⟩
  have count := (nd.sublist List.filter_sublist).length_le_of_subset sub
  rw [show (points.filter (first 4)).length = 4 by decide +kernel] at count
  simpa only [tips,List.filter_append,List.length_append] using count

theorem safe {F : Family} (nf : NoFour F) (cov : Covers F (first 4))
    (p : Private F) (cl : Closed F 4) : NoFour (enlarge F) := by
  intro a b c d ma mb mc md ab ac ad bc bd cd
  have upper := total_tips ma.1 mb.1 mc.1 md.1 ab ac ad bc bd cd
  have posA := tip_pos cov ma
  have posB := tip_pos cov mb
  have posC := tip_pos cov mc
  have posD := tip_pos cov md
  exact nf _ _ _ _ (original p cl ma (by omega)) (original p cl mb (by omega))
    (original p cl mc (by omega)) (original p cl md (by omega)) ab ac ad bc bd cd

theorem enlarge_cover {F : Family} (cov : Covers F (first 4)) : Covers (enlarge F) (first 4) := by
  intro a ha m
  have pos := tip_pos cov (a:=a) ⟨ha,m⟩
  unfold tips at pos
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  exact (hit_iff _ _).mpr ⟨x,List.mem_filter.mp hx⟩

theorem keep_full {F : Family} (h : Full F) {i j : Point} (lt : i.val < j.val) :
    Full (compress i j F) := by
  intro a ha small
  have ma := h a ha small
  by_cases u : up i j a
  · have bound : j.val < 11 := of_decide_eq_true (List.all_eq_true.mp small j u.1)
    have hs : inEleven (acted i j a) = true := by
      apply List.all_eq_true.mpr
      intro x hx
      rw [mem_action] at hx
      by_cases xi : x=i
      · subst x; exact decide_eq_true (Nat.lt_trans lt bound)
      by_cases xj : x=j
      · subst x; exact decide_eq_true bound
      simp only [flip,xi,xj,↓reduceIte] at hx
      exact List.all_eq_true.mp small x hx
    simp [compress,ma,h _ (action_edge i j ha) hs]
  · simp [compress,ma,u]

end EMC.Move
#print axioms EMC.Move.safe
#print axioms EMC.Move.keep_full


/-! ## Reduction.lean -/

namespace EMC.Move
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def Result (n u : Nat) : Prop :=
  ∃ G : Family, Shifted G ∧ NoFour G ∧ n ≤ card G ∧
    misses G (first 5) ≤ u ∧ 0 < misses G (first 3)

theorem first_four_five {G : Family} (cov : Covers G (first 4)) : Covers G (first 5) := by
  intro a ha ma
  obtain ⟨x,hx,h4⟩ := hit_point (cov a ha ma)
  have le : x.val < 4 := of_decide_eq_true h4
  exact (hit_iff _ _).mpr ⟨x,hx,decide_eq_true (by omega : x.val < 5)⟩

theorem full_exterior {G : Family} (h : Full G) : 0 < misses G (first 3) := by
  apply Nat.pos_of_ne_zero
  intro zero
  have cov := (miss_zero _ _).mp zero
  have e := cov _ early_facts.1 (h earlyA early_facts.1 (by decide +kernel))
  rw [Star,early_facts.2.2.2.1] at e
  contradiction

theorem blocked_result {F : Family} (nf : NoFour F) (nc : ¬Covered F)
    {T : Mask} (ht : maskSize T = 4) (cov : Covers F T) {n u : Nat} (le : n ≤ card F) :
    Result n u := by
  obtain ⟨B,nb,cb,sb,mb⟩ := normalize nf nc T 4 (ht.trans (by decide +kernel))
  have covB := (miss_zero B _).mp (mb.trans ((miss_zero _ _).mpr cov))
  let P := fun G : Family => NoFour G ∧ Covers G (first 4) ∧ Private G ∧ card G = card F
  have start : P B := ⟨nb,covB,private_start covB cb,sb⟩
  obtain ⟨H,⟨nh,ch,ph,sh⟩,closed⟩ := terminal (k:=4) P start (by
    rintro G ⟨ng,cg,pg,sg⟩ i j lo lt
    exact ⟨compress_free i j ng,cover_stays cg lt,private_stays pg lo lt,
      (compress_size i j G).trans sg⟩)
  have larger : card H ≤ card (enlarge H) :=
    (compare_filters allEdges H (enlarge H) (by intro a _ ha; simp [enlarge,ha])).1
  let Q := fun G : Family => NoFour G ∧ Covers G (first 4) ∧ Full G ∧ n ≤ card G
  have initial : Q (enlarge H) := ⟨safe nh ch ph closed,enlarge_cover ch,
    by intro a _ ha; simp [enlarge,ha],by omega⟩
  obtain ⟨G,⟨ng,cg,fg,sz⟩,st⟩ := terminal (k:=0) Q initial (by
    rintro A ⟨na,ca,fa,sa⟩ i j _ lt
    exact ⟨compress_free i j na,cover_stays ca lt,keep_full fa lt,by rw [compress_size];exact sa⟩)
  have nil := (miss_zero _ _).mpr (first_four_five cg)
  exact ⟨G,stable st,ng,sz,by omega,full_exterior fg⟩

/-- Effective shifts lower the potential. At a minimum among families
without a triple cover, either all shifts are inert or one introduces
a triple cover. The latter case supplies the irredundant four-cover. -/
theorem transfer {F : Family} (nf : NoFour F) (nc : ¬Covered F)
    (T : Mask) (ht : maskSize T = 5) : Result (card F) (misses F T) := by
  obtain ⟨B,nb,cb,sb,mb⟩ := normalize nf nc T 5 (ht.trans (by decide +kernel))
  let P := fun G : Family => NoFour G ∧ ¬Covered G ∧ card G = card F ∧
    misses G (first 5) ≤ misses F T
  have start : P B := ⟨nb,cb,sb,Nat.le_of_eq mb⟩
  obtain ⟨G,⟨ng,cg,sg,mg⟩,minimal⟩ := minimize P energy B start
  by_cases q : ∃ i j : Point, i.val < j.val ∧ Covered (compress i j G)
  · obtain ⟨i,j,_,cov⟩ := q
    obtain ⟨S,hs,cs⟩ := blocked cg cov
    exact blocked_result ng cg hs cs (Nat.le_of_eq sg.symm)
  · have cl : Closed G 0 := by
      intro i j _ lt a ma upa
      apply Classical.byContradiction
      intro lack
      have z : P (compress i j G) := ⟨compress_free i j ng,fun h => q ⟨i,j,lt,h⟩,
        (compress_size i j G).trans sg,Nat.le_trans (compress_misses lt G) mg⟩
      exact Nat.not_lt_of_le (minimal _ z) (lighter lt ma upa lack)
    refine ⟨G,stable cl,ng,Nat.le_of_eq sg.symm,mg,Nat.pos_of_ne_zero ?_⟩
    intro zero
    exact cg ⟨first 3,by decide +kernel,(miss_zero G _).mp zero⟩

end EMC.Move
#print axioms EMC.Move.blocked_result
#print axioms EMC.Move.transfer


/-! ## NearCover.lean -/

namespace EMC
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

/-- Intermediate facts, constructed below from the spectral estimate. -/
structure Model (G : Family) (s t : Stats) : Prop where
  sample : t.Sample
  realized : s.Below t
  count : s.Accounting (card G)
  exterior : s.outer = 4000*s.n*(misses G (first 3) : Int)
  momentK : Stats.Moment s.n s.x4 s.kk
  momentM : Stats.Moment s.n s.m s.mm
  drop13 : s.x1 ≤ s.y13
  drop35 : s.x3 ≤ s.y35
  marginals : Dummy.Marginals G s

theorem middle_total {G : Family} (shift : Shifted G) :
    (Draw.aggregate G Draw.population).m = (Draw.times Draw.population (Draw.middle G) : Int) := by
  have eq : Draw.times Draw.population (Draw.middle G) + Draw.times Draw.population (Draw.X G 3) =
      Draw.times Draw.population (Draw.X G 0) := by
    unfold Draw.times
    rw [← Sampling.add]
    apply Sampling.congr
    intro l hl
    exact Draw.middle_split shift (Draw.valid 4 Trace.tail hl).2.1
  change (Draw.times Draw.population (Draw.X G 0) : Int) -
    (Draw.times Draw.population (Draw.X G 3) : Int) = _
  rw [← eq,Int.natCast_add,Int.add_sub_cancel]

theorem make_model {G : Family} (shift : Shifted G)
    (nf : NoFour G) (cov : Covers G (first 5)) : ∃ s t, Model G s t := by
  obtain ⟨t,st,obs⟩ := Draw.whole_sample shift nf
  have h := Draw.exact_marginals G
  have hn := (Stats.observed st obs).2.1
  refine ⟨_,t,st,obs,Trace.accounting cov h,Trace.exterior cov h,?_,?_,?_,?_,
    Trace.dummy_counts shift h⟩
  · exact Draw.spectral (fun a => G (3::a))
  · rw [middle_total shift]
    exact Draw.spectral (fun a => G (0::a) && !(G (3::a)))
  · exact Trace.drop_row hn h.x1 h.y13 (Trace.drop_bound shift (i:=0) (j:=2) (by decide) (by decide))
  · exact Trace.drop_row hn h.x3 h.y35 (Trace.drop_bound shift (i:=2) (j:=4) (by decide) (by decide))

theorem hole_row {G : Family} {s t : Stats} (model : Model G s t)
    (bound : 224808 ≤ missing G) : s.hrow ≤ 0 := by
  have hn := (Stats.observed model.sample model.realized).2.1
  have id := missing_identity G
  have le : (card G : Int) - 8031231 + 224808 ≤ (misses G (first 3) : Int) := by omega
  have h := Int.mul_le_mul_of_nonneg_left le (show 0 ≤ 4000*s.n by omega)
  rw [Int.mul_add, ← model.exterior] at h
  have count := model.count
  unfold Stats.Accounting at count
  rw [count] at h
  unfold Stats.hrow Stats.gain
  omega

/-- The five-covered branch, with explicit open inputs. -/
theorem five_covered (lopez : Lopez29)
    {G : Family} (shift : Shifted G) (matchFree : NoFour G)
    (cover : Covers G (first 5)) (ext : 2 ≤ misses G (first 3)) :
    card G + 62001 ≤ 8031231 := by
  obtain ⟨s,t,model⟩ := make_model shift matchFree cover
  have holes := hole_row model (Witness.two shift matchFree ext)
  exact Stats.deficit model.sample model.realized
    ⟨model.momentK,model.momentM,holes,model.drop13,model.drop35,
      fun _ _ => Dummy.rank_seven lopez matchFree
        (Stats.observed model.sample model.realized).2.1 model.marginals⟩ model.count

/-- Return from the deleted family to the full shifted family.
In the one-exterior case there is no deletion penalty. -/
theorem shifted_deficit
    (lopez : Lopez29)
    {G : Family} (shift : Shifted G) (matchFree : NoFour G)
    (ext : 0 < misses G (first 3)) :
    card G + 62001 ≤ 8031231 + misses G (first 5) := by
  by_cases h : misses G (first 3) = 1
  · have holes := Witness.one shift matchFree ext
    have id := missing_identity G
    omega
  · have surv := survive shift (by omega)
    have result := five_covered lopez (cut_shifted shift) (cut_noFour matchFree)
      (cut_cover G) surv
    have split := cut_card G
    omega

/-- The quantitative no-triple-cover bound, for every chosen five-set.
The rank-seven bound on 29 points is the only external hypothesis. -/
theorem quantitative (lopez : Lopez29) {F : Family} (nf : NoFour F)
    (nc : ¬Covered F) (T : Mask) (size : maskSize T = 5) :
    card F + 62001 ≤ 8031231 + misses F T := by
  obtain ⟨G,shift,free,le,miss,ext⟩ := Move.transfer nf nc T size
  have deficit := shifted_deficit lopez shift free ext
  omega

/-- The target conditional on the explicit 29-point rank-seven input. -/
theorem nearCover_of_Lopez (lopez : Lopez29) : NearCover33 := by
  intro F matchFree near
  by_cases h : Covered F
  · exact covered_case h
  obtain ⟨T,sz,miss⟩ := near
  have deficit := quantitative lopez matchFree h T sz
  exact ⟨by omega, fun _ => by omega, full_card⟩

end EMC

#print EMC.Lopez29
#print EMC.NearCover33
#check EMC.quantitative
#check EMC.nearCover_of_Lopez
#print axioms EMC.make_model
#print axioms EMC.hole_row
#print axioms EMC.five_covered
#print axioms EMC.shifted_deficit
#print axioms EMC.quantitative
#print axioms EMC.nearCover_of_Lopez
