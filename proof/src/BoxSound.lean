import BoxCheck
namespace EMC.U
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {F : Family} {k : Nat}
def EdgesAt (k : Nat) := ∀ e ∈ bucket k, e ∈ allEdges

theorem absent_count (sh : Shifted F) (hk : EdgesAt k) {r : Edge}
    (hr : r ∈ allEdges) (neg : F r = false) :
    num (later r) k ≤ holes F k := by
  rw [num_eq]
  exact (compare_filters _ _ _ (fun e he h => by
    simp [forced_missing sh hr neg (hk e he) h] : ∀ e ∈ bucket k, testOn (later r) e = true →
      (!(F e)) = true)).1

theorem present_count (sh : Shifted F) (hk : EdgesAt k) {r : Edge}
    (hr : Member F r) : num (before r) k ≤ ((bucket k).filter F).length := by
  rw [num_eq]
  exact (compare_filters (bucket k) _ F
    (fun e he h => forced_present sh hr (hk e he) h)).1

theorem no_both_count (sh : Shifted F) (hk : EdgesAt k) (p : F P = false) (q : F Q = false) :
    either (later P) (later Q) k ≤ holes F k := by
  rw [either_eq]
  unfold holes
  apply (compare_filters _ _ _ ?_).1
  intro e he h
  rcases Bool.or_eq_true _ _ |>.mp h with a|b
  · simp [forced_missing sh present_edges.1 p (hk e he) a]
  · simp [forced_missing sh present_edges.2.1 q (hk e he) b]

theorem dead_count (sh : Shifted F) (nf : NoFour F) (hk : EdgesAt k) {r : Edge}
    (hr : Member F r) : dead r k ≤ holes F k := by
  rw [dead,any3_eq]
  unfold holes
  apply (compare_filters _ _ _ ?_).1
  intro e he h
  simp [forced_deadline sh nf hr (hk e he) h]

theorem lower_count (sh : Shifted F) (nf : NoFour F) (hk : EdgesAt k) {v : Region}
    (facts : Facts v F) : lower v k ≤ holes F k := by
  cases v with
  | p1 => exact dead_count sh nf hk ⟨present_edges.1,facts⟩
  | q1 =>
    exact Nat.max_le.mpr ⟨absent_count sh hk present_edges.1 facts.1,
      dead_count sh nf hk ⟨present_edges.2.1,facts.2⟩⟩
  | q0high | q0low => exact no_both_count sh hk facts.1 facts.2.1

theorem live_count (sh : Shifted F) (hk : EdgesAt k) {v : Region} (facts : Facts v F) :
    live v k ≤ ((bucket k).filter F).length := by
  cases v with
  | p1 => exact present_count sh hk ⟨present_edges.1,facts⟩
  | q1 => exact present_count sh hk ⟨present_edges.2.1,facts.2⟩
  | q0high => exact present_count sh hk facts.2.2
  | q0low => exact Nat.max_le.mpr ⟨present_count sh hk facts.2.2.2,present_count sh hk facts.2.2.1⟩

def Bounds (v : Region) (r : Cert) := ∀ c ∈ r.columns.flatten, colOK v c = true

theorem boxes {v : Region} {r : Cert} (h : Bounds v r) (sh : Shifted F) (nf : NoFour F)
    (facts : Facts v F) : Correct r ∧ Box r (holes F) := by
  have hc : Correct r := by
    intro c a
    exact (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp (h c a)).1)).1
  refine ⟨hc,?_⟩
  intro c a
  obtain ⟨_,len,mem⟩ := profile_info (hc c a)
  have hk : EdgesAt (key c) := fun e he => (mem e he).1
  have lo' := lower_count sh nf hk facts
  have hi' := live_count sh hk facts
  have both' : ((bucket (key c)).filter F).length + holes F (key c) = wt c :=
    (complementary _ _).trans len
  have b := h c a
  simp only [colOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at b
  omega

theorem cert_bound {v : Region} {r : Cert} {t j ub} (ok : Checked r t j ub)
    (hc : Bounds v r) (sh : Shifted F) (nf : NoFour F) (facts : Facts v F)
    (rows : Rows r (holes F)) : card F ≤ ub := by
  obtain ⟨correct,box⟩ := boxes hc sh nf facts
  have e := accounting ok correct F
  have l := sound ok box rows
  omega

end EMC.U
#print axioms EMC.U.cert_bound
#check EMC.U.cert_bound
