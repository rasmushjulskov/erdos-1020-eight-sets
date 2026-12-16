import SliceThreshold
import MarkedStep

/-! The two sides of the intersection matrix are the exterior members
and the sets that extend to a missing edge at exactly one centre. -/
namespace Erdos1020.Slice
open Finset Four Four.Next Erdos1020Proof Exterior
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n l : ℕ} {a : Edge n} {F : Family n}

def pool (n : ℕ) := (univ : Edge n) \ segment n 3

theorem pool_card (hn : 3 ≤ n) : (pool n).card = n-3 := by
  rw [pool,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,segment_count hn]

def holes (F : Family n) (l : ℕ) :=
  (segment n 3 ×ˢ (pool n).powersetCard l).filter (fun p => insert p.1 p.2 ∉ F)

abbrev attach (p : Fin n × Edge n) := insert p.1 p.2

theorem outside (G : Game F (l+1)) : outs F ⊆ (pool n).powersetCard (l+1) := by
  intro a ha
  obtain ⟨m,e⟩ := mem_filter.mp ha
  exact mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨subset_univ _,outside_avoids _ e⟩,G.uniform _ m⟩

theorem hole_info {p : Fin n × Edge n} (hp : p ∈ holes F l) :
    p.1 ∈ segment n 3 ∧ Disjoint p.2 (segment n 3) ∧ p.2.card = l ∧ attach p ∉ F := by
  obtain ⟨hz,hm⟩ := mem_filter.mp hp
  obtain ⟨hc,hy⟩ := mem_product.mp hz
  obtain ⟨s,e⟩ := mem_powersetCard.mp hy
  exact ⟨hc,(subset_sdiff.mp s).2,e,hm⟩

theorem hole_count (F : Family n) (l : ℕ) :
    (holes F l).card ≤ (meetFamily (segment n 3) (l+1) \ F).card := by
  apply card_le_card_of_injOn attach
  · intro p hp
    obtain ⟨c,d,t,h⟩ := hole_info hp
    have ne : p.1 ∉ p.2 := fun m => disjoint_left.mp d m c
    refine mem_sdiff.mpr ⟨meet_mem.mpr ⟨by rw [attach,card_insert_of_notMem ne,t],?_⟩,h⟩
    exact fun dis => disjoint_left.mp dis (mem_insert_self _ _) c
  · intro p hp q hq eq
    obtain ⟨c,d,_,_⟩ := hole_info hp
    obtain ⟨b,e,_,_⟩ := hole_info hq
    have first : p.1 = q.1 := by
      have m : p.1 ∈ attach q := eq ▸ (mem_insert_self p.1 p.2 : p.1 ∈ attach p)
      exact (mem_insert.mp m).resolve_right (fun v => disjoint_left.mp e v c)
    have h := congrArg (fun z : Edge n => z.erase q.1) eq
    have u : q.1 ∉ p.2 := fun v => disjoint_left.mp d v b
    have v : q.1 ∉ q.2 := fun w => disjoint_left.mp e w b
    exact Prod.ext first (by simpa only [attach,first,erase_insert u,erase_insert v] using h)

theorem disjoint_count (hn : 3 ≤ n) (da : Disjoint a (segment n 3))
    (cap : 3*l ≤ n-3-a.card) (bl : Blocks F a) :
    (n-3-a.card).choose l ≤ ((holes F l).filter fun p => Disjoint p.2 a).card := by
  obtain ⟨d⟩ := chart_exists (t:=n-3-a.card) da (by
    have sz := card_le_univ (a ∪ segment n 3)
    rw [card_union_of_disjoint da,segment_count hn,Fintype.card_fin] at sz
    omega)
  have lower := d.regular cap (Subset.refl _) bl
  rw [← d.gcard (empty_subset _) F l] at lower
  apply lower.trans
  apply le_trans _ (card_image_le (f:=attach) (s:=(holes F l).filter fun p => Disjoint p.2 a))
  apply card_le_card
  intro b hb
  obtain ⟨i,v,hv,eq⟩ := d.gmem.mp hb
  obtain ⟨sz,out⟩ := d.hmem.mp hv
  have sep := disjoint_union_right.mp (d.away v)
  have pt : v.map d.f ⊆ pool n := subset_sdiff.mpr ⟨subset_univ _,sep.2⟩
  have size := (card_map (f:=d.f) (s:=v)).trans sz
  refine mem_image.mpr ⟨(d.c i,v.map d.f),mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨d.cm i,mem_powersetCard.mpr ⟨pt,size⟩⟩,?_⟩,sep.1⟩,?_⟩
  · simpa only [empty_union,Chart.petal] using out
  · simpa only [empty_union,Chart.petal,attach] using eq

theorem proper_overlap (G : Game F (l+1)) (ha : a ∈ outs F)
    {p : Fin n × Edge n} (hp : p ∈ holes F l) :
    (p.2 ∩ a).card < l := by
  obtain ⟨c,_,sz,out⟩ := hole_info hp
  obtain ⟨ma,oa⟩ := mem_filter.mp ha
  have ca := G.uniform _ ma
  have sub : p.2 ∩ a ⊆ p.2 := inter_subset_left
  by_contra! h
  have sa := inter_eq_left.mp (eq_of_subset_of_card_le sub (sz.le.trans h))
  have one : (a \ p.2).card = 1 := by rw [card_sdiff_of_subset sa,ca,sz]; omega
  obtain ⟨j,hj⟩ := card_eq_one.mp one
  have hj' := mem_sdiff.mp (show j ∈ a \ p.2 by rw [hj]; exact mem_singleton_self _)
  have eq : a.erase j = p.2 := by
    refine (eq_of_subset_of_card_le (show p.2 ⊆ a.erase j from ?_) ?_).symm
    · intro x hx
      exact mem_erase.mpr ⟨fun e => hj'.2 (e ▸ hx),sa hx⟩
    · rw [card_erase_of_mem hj'.1,ca,sz]; omega
  have lt : p.1 < j := (segment_mem.mp c).trans_le ((empty_prefix _ _).mp oa j hj'.1)
  have free : p.1 ∉ a := fun h => disjoint_left.mp (outside_avoids _ oa) h c
  apply out
  rw [attach,← eq]
  exact G.sh _ _ lt _ ma hj'.1 free

end Erdos1020.Slice
#print axioms Erdos1020.Slice.disjoint_count
#print axioms Erdos1020.Slice.proper_overlap
