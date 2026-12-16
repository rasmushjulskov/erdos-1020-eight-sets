import PremiumChecks

/-! Derive each kind of projection row from a deterministic pattern, a
budget and the local calculations.  There is no separate assumption on
the uniformity of the draws or on fallback edges for individual inputs. -/
namespace EMC.U.Projection.Pricing
open Assembly Scatter
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {C : Cert} {v : Region} {t j : Int} {ub : Nat}

theorem correct (ok : Bounds v C) : Correct C := by
  intro c h
  exact (Bool.and_eq_true _ _ |>.mp ((Bool.and_eq_true _ _ |>.mp (ok c h)).1)).1

theorem row7 (h : Checked C t j ub) (b : Bounds v C) (a : Nat) (R : Recipe C 29 7) :
    Flexible v (Assembly.weighted a (liftGap (terms R) 657800)) :=
  .usual (.seven (expansion R (correct b)) a (distribution h (correct b) R))

theorem row6 (h : Checked C t j ub) (b : Bounds v C) (a : Nat) (R : Recipe C 25 6) :
    Flexible v (Assembly.weighted a (liftGap (terms R) 74613)) :=
  .usual (.six (expansion R (correct b)) a (distribution h (correct b) R))

theorem anchored_row (h : Checked C t j ub) (b : Bounds v C) (a : Nat) (R : Recipe C 25 6)
    (p : Fixed) (d : Dominates p) (anc : Anchor v (unpack p.target))
    (ok : ∀ s, capCheck (R.budget s) (unpack p.code) = true) :
    Flexible v (Assembly.weighted a (liftGap (terms R) 76153)) := by
  have fall : FallbackSite R (unpack p.target) :=
    fun s _ ha h9 => ⟨_,d.1,cap_sound (ok s) ha h9,d.2.2⟩
  exact .fixed (expansion R (correct b)) a (distribution h (correct b) R) anc
    (alternative (correct b) fall)

theorem quoted_row (h : Checked C t j ub) (b : Bounds v C) (a : Nat) (R : Recipe C 25 6)
    (q : Quote) (d : Details q) (reg : q.partialOnly = true → v = .q0high ∨ v = .q0low)
    (ok : ∀ s, capCheck (R.budget s) (unpack q.code) = true) :
    Flexible v (premium (terms R) q.key a q.count q.base) := by
  obtain ⟨ht,n,len,pos,rule⟩ := d
  have cap := alternative (correct b) (cap_fallback (R:=R) ht ok)
  have uni := distribution h (correct b) R
  cases which : q.partialOnly <;> simp only [which,Bool.false_eq_true,↓reduceIte] at rule
  · rw [rule.2.1,← len,rule.2.2]
    exact .profile _ a uni ht cap n rule.1
  · rw [← rule.1,← rule.2]
    rw [← rule.1] at pos
    exact .partialProfile _ a uni ht cap n pos (reg which)
end EMC.U.Projection.Pricing
#print axioms EMC.U.Projection.Pricing.row7
#print axioms EMC.U.Projection.Pricing.quoted_row
