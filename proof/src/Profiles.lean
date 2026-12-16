import Deadline
import Sound
namespace EMC.U
open Sampling
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
abbrev Plan := List (Edge × Nat)
def sites (p : Plan) : Edge := (p.map Prod.fst).flatten
def size (p : Plan) := (p.map Prod.snd).sum
def volume : Plan → Nat
  | [] => 1
  | (b,k)::p => binom b.length k * volume p
def realize : Plan → List Edge
  | [] => [[]]
  | (b,k)::p => (picks b k).flatMap fun x => (realize p).map (x ++ ·)

theorem sites_cons (b : Edge) (k : Nat) (p : Plan) :
    sites ((b,k)::p) = b ++ sites p := rfl
theorem realize_length (p : Plan) : (realize p).length = volume p := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    rcases s with ⟨b,k⟩
    rw [realize,Draw.length_flat]
    simp only [List.length_map,ih,const,picks_length,volume]

theorem realize_mem {p : Plan} {e : Edge} (he : e ∈ realize p) :
    e.Sublist (sites p) ∧ e.length = size p := by
  induction p generalizing e with
  | nil =>
    simp [realize] at he
    subst e; exact ⟨.slnil,rfl⟩
  | cons s p ih =>
    rcases s with ⟨b,k⟩
    rw [realize] at he
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    obtain ⟨sx,lx⟩ := (mem_picks _ _ _).mp hx
    obtain ⟨sy,ly⟩ := ih hy
    exact ⟨sx.append sy,by simp [lx,ly,size]⟩

theorem flat_nodup {α β : Type} {xs : List α} (g : α → List β)
    (nd : xs.Nodup) (one : ∀ a ∈ xs, (g a).Nodup)
    (apart : ∀ a ∈ xs, ∀ b ∈ xs, ∀ z ∈ g a, z ∈ g b → a = b) :
    (xs.flatMap g).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨notmem,rest⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨one a (by simp),ih rest (fun b hb => one b (by simp [hb]))
      (fun b hb c hc => apart b (by simp [hb]) c (by simp [hc])),?_⟩
    rintro z hz w hw rfl
    obtain ⟨b,hb,hzb⟩ := List.mem_flatMap.mp hw
    exact notmem ((apart a (by simp) b (by simp [hb]) z hz hzb).symm ▸ hb)

theorem realize_nodup (p : Plan) (nd : (sites p).Nodup) : (realize p).Nodup := by
  induction p with
  | nil => simp [realize]
  | cons s p ih =>
    rcases s with ⟨b,k⟩
    obtain ⟨head,tail,_⟩ := List.nodup_append.mp nd
    rw [realize]
    apply flat_nodup _ (picks_nodup head _)
    · intro a _
      exact List.Pairwise.map (a ++ ·) (fun _ _ h e => h (List.append_cancel_left e)) (ih tail)
    · intro a ha b hb z za zb
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp za
      obtain ⟨v,_,eq⟩ := List.mem_map.mp zb
      exact List.append_inj_left eq.symm ((Witness.length_free ha).trans (Witness.length_free hb).symm)

/-- Each three-bit digit gives a block occupancy, most significant first. -/
def plan (k : Nat) : Plan :=
  [([0], k / 1073741824 % 8), ([1], k / 134217728 % 8), ([2], k / 16777216 % 8),
   ([3,4,5,6], k / 2097152 % 8), ([7,8,9,10], k / 262144 % 8),
   ([11,12,13,14], k / 32768 % 8), ([15,16,17,18], k / 4096 % 8),
   ([19,20,21,22], k / 512 % 8), ([23,24,25,26], k / 64 % 8),
   ([27,28,29,30], k / 8 % 8), ([31,32], k % 8)]

theorem sites_plan (k) : sites (plan k) = points := by rfl
def unit (i : Point) : Nat :=
  if i.val < 3 then 8^(10-i.val) else 8^(7-(i.val-3)/4)
def code (e : Edge) := total e unit

def packed : Plan → Nat
  | [] => 0
  | (b,k)::p => k * unit (b.headD 0) + packed p
def uniform (p : Plan) : Prop :=
  ∀ s ∈ p, ∀ x ∈ s.1, unit x = unit (s.1.headD 0)

theorem uniform_plan (k) : uniform (plan k) := by
  intro s h
  simp only [plan,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide +kernel

theorem code_realized {p : Plan} {e : Edge} (hu : uniform p) (h : e ∈ realize p) :
    code e = packed p := by
  induction p generalizing e with
  | nil =>
    simp [realize] at h; subst e; rfl
  | cons s p ih =>
    rcases s with ⟨b,k⟩
    rw [realize] at h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have same : total x unit = k * unit (b.headD 0) := by
      rw [← Witness.length_free hx,← const]
      exact Sampling.congr x (fun z hz => hu (b,k) (by simp) z ((Witness.sub_free hx).subset hz))
    rw [code,Witness.total_append,same,packed]
    exact congrArg (_ + ·) (ih (fun s hs => hu s (by simp [hs])) hy)

def bucket (k : Nat) := realize (plan k)
def holes (F : Family) (k : Nat) := ((bucket k).filter (fun e => !(F e))).length
def profileOK (c : Nat) : Bool :=
  let p := plan (key c)
  packed p == key c && size p == 8 && volume p == wt c

def Correct (r : Cert) := ∀ c ∈ r.columns.flatten, profileOK c = true

theorem profile_info {c : Nat} (hc : profileOK c = true) :
    (bucket (key c)).Nodup ∧ (bucket (key c)).length = wt c ∧
    ∀ e ∈ bucket (key c), e ∈ allEdges ∧ code e = key c := by
  simp only [profileOK,Bool.and_eq_true,beq_iff_eq] at hc
  refine ⟨realize_nodup _ (by rw [sites_plan];decide +kernel),
    (realize_length _).trans hc.2,?_⟩
  intro e he
  obtain ⟨sub,sz⟩ := realize_mem he
  rw [sites_plan] at sub
  exact ⟨(mem_picks _ _ _).mpr ⟨sub,sz.trans hc.1.2⟩,
    (code_realized (uniform_plan _) he).trans hc.1.1⟩

theorem distinct {cs : List Nat} (hs : cs.Pairwise (fun c d => key c < key d))
    {c d : Nat} (hc : c ∈ cs) (hd : d ∈ cs) (eq : key c = key d) : c = d := by
  induction cs with
  | nil => simp at hc
  | cons x xs ih =>
    obtain ⟨lt,pw⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hc with rfl|a <;> rcases List.mem_cons.mp hd with rfl|b
    · rfl
    · have := lt d b; omega
    · have := lt c a; omega
    · exact ih pw a b

theorem to_sum (l : List Nat) (f : Nat → Nat) : total l f = (l.map f).sum := by
  induction l <;> simp_all [total]

theorem accounting {r : Cert} {t j ub} (ok : Checked r t j ub) (hc : Correct r)
    (F : Family) : card F + mass r (holes F) = 13884156 := by
  obtain ⟨_,parts⟩ := ok.parts
  obtain ⟨order,_,totalw,_⟩ := parts.spec
  let cs := r.columns.flatten
  let catalogue := cs.flatMap (fun c => bucket (key c))
  have sub : catalogue ⊆ allEdges := by
    intro e he
    obtain ⟨c,hc',h⟩ := List.mem_flatMap.mp he
    exact ((profile_info (hc c hc')).2.2 _ h).1
  have nd : catalogue.Nodup := by
    have nc : cs.Nodup := order.2.2.imp (by intro a b lt eq;subst b;omega)
    apply flat_nodup _ nc (fun c h => (profile_info (hc c h)).1)
    intro a ha b hb e ea eb
    exact distinct order.2.2 ha hb (((profile_info (hc a ha)).2.2 _ ea).2.symm.trans
      ((profile_info (hc b hb)).2.2 _ eb).2)
  have length : catalogue.length = 13884156 := by
    unfold catalogue
    rw [Draw.length_flat,Sampling.congr cs (g:=wt) (fun c h => (profile_info (hc c h)).2.1)]
    rw [zNat] at totalw
    rw [to_sum]; exact Int.natCast_inj.mp totalw
  have allLength : allEdges.length = 13884156 := by rw [allEdges,picks_length,points_length,numerical.1]
  have rev : allEdges ⊆ catalogue := by
    intro e he
    apply Classical.byContradiction
    intro missing
    have nd' := List.nodup_cons.mpr (And.intro missing nd)
    have le := nd'.length_le_of_subset (show e :: catalogue ⊆ allEdges from
      by intro a ha; rcases List.mem_cons.mp ha with rfl | m;exact he;exact sub m)
    rw [List.length_cons] at le; omega
  have perm : catalogue.Perm allEdges := List.perm_ext_iff_of_nodup nd allEdges_nodup |>.mpr
    (fun _ => ⟨fun h => sub h,fun h => rev h⟩)
  have massEq : mass r (holes F) = (catalogue.filter (fun e => !(F e))).length := by
    rw [← Sampling.count,Draw.total_flat]
    simp only [Sampling.count]
    exact (to_sum cs (fun c => holes F (key c))).symm
  rw [massEq,(perm.filter _).length_eq,card,complementary,allLength]

end EMC.U
#print axioms EMC.U.accounting
#check EMC.U.accounting
