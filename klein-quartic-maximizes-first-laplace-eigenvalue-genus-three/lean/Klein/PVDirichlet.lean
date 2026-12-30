import PVSegments
import PVGradient
import CSFinite

/-! # The Poisson equation transfers a classical Poincaré inequality
The only functions solved for are Lipschitz right hand sides of mean zero.
The scalar product estimate is the nonnegativity of a single square. -/
namespace Klein.Hexagonal.Poisson
open Filter Set MeasureTheory Metric Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {X : Type} [MetricSpace X]
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [IsFiniteMeasure (μH[2] : Measure X)] {u w f : X → ℝ}

theorem poincare_step {g : ℝ} (p : 0 ≤ g) (t : Test f)
    (d : Along u w) (flow : Motion μH[2] f u w)
    (pc : g*(∫ x, u x ^ 2 ∂μH[2]) ≤ ∫ x, w x ^ 2 ∂μH[2]) :
    g ≤ rayleigh f := by
  obtain ⟨_,hf⟩ := t.lip
  obtain ⟨_,hu⟩ := d.lip
  have cf := hf.continuous
  have cu := hu.continuous
  have iu : Integrable (fun x => u x ^ 2) μH[2] :=
    (cu.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iuf : Integrable (fun x => u x * f x) μH[2] :=
    (cu.mul cf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have a : 2*g*(∫ x, u x * f x ∂μH[2]) ≤
      (∫ x, f x ^ 2 ∂μH[2]) + g^2*(∫ x, u x ^ 2 ∂μH[2]) := by
    rw [←integral_const_mul,←integral_const_mul,←integral_add t.mass (iu.const_mul _)]
    apply integral_mono (iuf.const_mul _) (t.mass.add (iu.const_mul _))
    intro x
    change 2*g*(u x * f x) ≤ f x ^ 2 + g^2 * u x ^ 2
    linarith only [sq_nonneg (f x - g*u x)]
  rw [flow.green hu] at a
  have b : g*(∫ x, w x ^ 2 ∂μH[2]) ≤ ∫ x, f x ^ 2 ∂μH[2] := by
    linarith only [a,mul_le_mul_of_nonneg_left pc p]
  exact (le_div_iff₀ t.positive).mpr (by
    linarith only [flow.dual hf p,mul_le_mul_of_nonneg_left b p])

theorem rayleigh_of_along (d : Along u w) (zero : ∫ x, u x ∂μH[2] = 0)
    (mass : 0 < ∫ x, u x ^ 2 ∂μH[2]) :
    first X ≤ (∫ x, w x ^ 2 ∂μH[2]) / (∫ x, u x ^ 2 ∂μH[2]) := by
  obtain ⟨_,hu⟩ := d.lip
  have t := of_mean_zero hu zero mass
  have hw : Integrable (fun x => w x ^ 2) μH[2] :=
    (d.cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : (∫ x, slope u x ^ 2 ∂μH[2]) ≤ ∫ x, w x ^ 2 ∂μH[2] :=
    integral_mono t.energy hw (fun x => pow_le_pow_left₀ (slope_nonneg u x) (d.local_bound x) 2)
  exact t.upper.trans (div_le_div_of_nonneg_right h mass.le)

#print axioms poincare_step
#print axioms rayleigh_of_along
end
end Klein.Hexagonal.Poisson
