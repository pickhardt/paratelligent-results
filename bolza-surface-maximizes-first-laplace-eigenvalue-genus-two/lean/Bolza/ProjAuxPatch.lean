import NineteenLocal

/-! # Gradient error of the normalized partition of unity

Both neighboring cutoffs have gradients bounded by 16. Each multiplies
a difference bounded by twice the value discrepancy. The gradients of
the two neighboring polynomial errors enter as a subconvex combination.
-/
namespace Bolza.Quasi
open Radial Mirror Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem Patch.slope_bound {t : Family} {D G u e : ℝ}
    (h : Patch t D G u e) : ‖h.v‖ ≤ |G| + 64*|D| := by
  have k (a : Side D G) : ‖(a.diff-u) • a.V‖ ≤ (2*|D|)*16 := by
    rw [norm_smul,Real.norm_eq_abs]
    have b := (abs_sub a.diff u).trans (add_le_add a.value h.error)
    rw [← two_mul] at b
    exact mul_le_mul b (a.cutoff.trans (raw _ a.near).2.1) (norm_nonneg _) (by positivity)
  have p := (raw _ h.a.near).1
  have q := (raw _ h.b.near).1
  have hp : 0 < 1 + (weight h.a.z + weight h.b.z) := by positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ‖(1+(weight h.a.z+weight h.b.z)) • h.v‖ := by
      rw [norm_smul,Real.norm_of_nonneg hp.le]
    _ ≤ (weight h.a.z*|G| + weight h.b.z*|G|) + ((2*|D|)*16 + (2*|D|)*16) := by
      rw [h.gradient]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
        ((norm_add_le _ _).trans (add_le_add (k h.a) (k h.b))))
      rw [norm_smul,norm_smul,Real.norm_of_nonneg p,Real.norm_of_nonneg q]
      exact add_le_add (mul_le_mul_of_nonneg_left h.a.slope p)
        (mul_le_mul_of_nonneg_left h.b.slope q)
    _ ≤ _ := by
      linarith only [abs_nonneg G,mul_nonneg (add_nonneg p q) (abs_nonneg D)]

namespace Lens
variable {t : Family}

theorem Local.slope_bound (l : Local) (t : Family) :
    ‖l.grad t‖ ≤ 100*0.00000000001 + 0.0000000006 := by
  apply (l.patch t).slope_bound.trans
  cases t <;> norm_num [D,G,valueUnits,slopeUnits,abs_div]

theorem Local.glue_bound (l : Local) (t : Family) :
    |l.diff t| ≤ 0.00000000001 := by
  apply (l.patch t).error.trans
  cases t <;> norm_num [D,valueUnits,abs_div]

theorem Pieces.slope_bound (q : Pieces t) {F : ℂ → ℝ}
    (h : F =ᶠ[𝓝 0] fun z => q.num z / q.den z) :
    ‖star (chartJet F).g - star (chartJet q.P).g‖ ≤ 100*0.00000000001 + 0.0000000006 := by
  have j := AtJet.ofSmooth (q.smooth.congr_of_eventuallyEq h)
  rw [← star_sub,norm_star,q.matchPolynomials.gradient (q.balance h j)]
  exact q.l.slope_bound t

#print axioms Patch.slope_bound
#print axioms Pieces.slope_bound
end Lens
end
end Bolza.Quasi
