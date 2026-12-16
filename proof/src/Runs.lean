import SplitPicks
namespace EMC.U.Projection.Concrete
open Sampling
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
variable {α β : Type} (sig : α → β)

def pushRun [DecidableEq β] (x : α) : List (List α) → List (List α)
  | (y::g)::gs => if sig x = sig y then (x::y::g)::gs else [x]::(y::g)::gs
  | gs => [x]::gs
def runs [DecidableEq β] : List α → List (List α)
  | [] => []
  | x::xs => pushRun sig x (runs xs)

def constantOn (g : List α) := ∃ b, ∀ x ∈ g, sig x = b
theorem layout [DecidableEq β] (xs : List α) :
    (runs sig xs).flatten = xs ∧ ∀ g ∈ runs sig xs, constantOn sig g := by
  induction xs with
  | nil => simp [runs]
  | cons x xs ih =>
    rw [runs]
    generalize runs sig xs = gs at *
    have singleton : constantOn sig [x] := ⟨sig x,by simp⟩
    have separate : ([x]::gs).flatten = x::xs ∧ ∀ g ∈ [x]::gs, constantOn sig g := by
      exact ⟨by rw [List.flatten_cons,ih.1]; rfl,fun _ h =>
        (List.mem_cons.mp h).elim (fun e => e.symm ▸ singleton) (ih.2 _)⟩
    match gs with
    | [] => exact separate
    | []::gs => exact separate
    | (y::g)::gs =>
      rw [pushRun]
      split
      · rename_i eq
        obtain ⟨b,hb⟩ := ih.2 (y::g) (by simp)
        constructor
        · rw [List.flatten_cons,← ih.1,List.flatten_cons];rfl
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|a
          · refine ⟨b,fun i hi => ?_⟩
            rcases List.mem_cons.mp hi with rfl|m
            · exact eq.trans (hb _ (by simp))
            · exact hb _ m
          · exact ih.2 z (List.mem_cons_of_mem _ a)
      · exact separate

def repItems : List (List α) → Nat → List (List α × Nat)
  | [],r => if r = 0 then [([],1)] else []
  | g::gs,r =>
    if (g::gs).flatten.length < r then [] else
    (ways g r).flatMap fun k => (repItems gs (r-k)).map
      (fun z => (g.take k ++ z.1,binom g.length k * z.2))

theorem prefix_match {x g : List α} {k : Nat} (h : constantOn sig g)
    (hx : x ∈ picks g k) : x.map sig = (g.take k).map sig := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨sx,len⟩ := (mem_picks _ _ _).mp hx
  have eq := List.map_eq_replicate_iff.mpr (fun i hi => hb i (sx.subset hi))
  rw [eq,len,List.map_take,List.map_eq_replicate_iff.mpr hb,List.take_replicate,
      Nat.min_eq_left (len ▸ sx.length_le)]

theorem compressed [DecidableEq α] (gs : List (List α)) (r : Nat) (val : List α → Nat)
    (nd : gs.flatten.Nodup) (h : ∀ g ∈ gs, constantOn sig g)
    (eq : ∀ x ∈ picks gs.flatten r, ∀ y ∈ picks gs.flatten r,
        x.map sig = y.map sig → val x = val y) :
    total (picks gs.flatten r) val = total (repItems gs r) (fun z => z.2 * val z.1) := by
  induction gs generalizing r val with
  | nil => cases r <;> simp [picks,repItems,total]
  | cons g gs ih =>
    rw [repItems]
    split
    · rename_i small
      have empty : picks (g::gs).flatten r = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro z hz
        obtain ⟨s,e⟩ := (mem_picks _ _ _).mp hz
        have := s.length_le
        omega
      rw [empty];rfl
    · rw [List.flatten_cons] at nd eq ⊢
      rw [← perm_total (split_picks nd r),sum_over,sum_over]
      apply Sampling.congr
      intro k hk
      obtain ⟨len,le⟩ := way.mp hk
      have chosen : g.take k ∈ picks g k :=
        (mem_picks _ _ _).mpr ⟨List.take_sublist _ _,by rw [List.length_take,Nat.min_eq_left len]⟩
      have mem {x y : List α} (hx : x ∈ picks g k) (hy : y ∈ picks gs.flatten (r-k)) :
          x++y ∈ picks (g++gs.flatten) r := by
        obtain ⟨sx,lx⟩ := (mem_picks _ _ _).mp hx
        obtain ⟨sy,ly⟩ := (mem_picks _ _ _).mp hy
        exact (mem_picks _ _ _).mpr ⟨sx.append sy,by rw [List.length_append,lx,ly,Nat.add_sub_of_le le]⟩
      let f := fun y => val (g.take k ++ y)
      have sub := ih (r-k) f (List.nodup_append.mp nd).2.1
        (fun c hc => h c (List.mem_cons_of_mem _ hc))
        (fun x hx y hy a => eq _ (mem chosen hx) _ (mem chosen hy) (by rw [List.map_append,List.map_append,a]))
      have same (x : List α) (hx : x ∈ picks g k) :
          total ((picks gs.flatten (r-k)).map (x ++ ·)) val = total (picks gs.flatten (r-k)) f := by
        rw [Witness.total_map]
        apply Sampling.congr
        intro y hy
        apply eq _ (mem hx hy) _ (mem chosen hy)
        rw [List.map_append,List.map_append,prefix_match sig (h g (by simp)) hx]
      rw [joinLayer,sum_over,Sampling.congr _ (g:=fun _ => total (picks gs.flatten (r-k)) f) same,
        Sampling.const,picks_length,sub,Witness.total_map,← Sampling.mul]
      exact Sampling.congr _ fun _ _ => (Nat.mul_assoc _ _ _).symm
end EMC.U.Projection.Concrete
#print axioms EMC.U.Projection.Concrete.compressed
