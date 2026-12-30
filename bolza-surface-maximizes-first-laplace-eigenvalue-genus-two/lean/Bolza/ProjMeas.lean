import NineteenCalculus
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-! # Measurable gradient components in centered frames

Continuity of a squared norm controls the energy without fixing a frame.
To represent the gradient itself by a complex function, it suffices for
the evaluations of the centered charts near zero to be measurable in the
base point. Directional difference quotients use those evaluations only.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Lens
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {X : Type} [MeasurableSpace X] {p : X → ℂ → X} {f : X → ℝ}

/-- A fixed directional coordinate of the differential is a pointwise
limit of measurable real functions. -/
theorem C2.dir_measurable (h : C2 p f) (hf : Measurable f)
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), Measurable fun x => p x z) (v : ℂ) :
    Measurable (fun x => dir v (chart p f x) 0) := by
  classical
  let Q (r : ℝ) (x : X) :=
    r • (chart p f x (0 + r⁻¹ • v) - chart p f x 0)
  have hq : ∀ᶠ r in atTop, Measurable (Q r) := by
    have t : Tendsto (fun r : ℝ => (0 + r⁻¹ • v) / 2) atTop (𝓝 (0 : ℂ)) := by
      simpa only [zero_smul, zero_add, zero_div] using
        ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v).div_const (2 : ℂ)
    filter_upwards [t.eventually hp] with r hr
    have hz : Measurable (fun x => chart p f x 0) := by
      exact hf.comp (show Measurable (fun x => p x (0 / 2)) by
        rw [zero_div]
        exact hp.self_of_nhds)
    exact ((hf.comp hr).sub hz).const_smul r
  let A (r : ℝ) : X → ℝ := if Measurable (Q r) then Q r else fun _ => 0
  have hm (r : ℝ) : Measurable (A r) := by
    unfold A
    split
    · assumption
    · exact measurable_const
  apply measurable_of_tendsto_metrizable' atTop hm
  refine Tendsto.congr' (f₁ := Q) ?_ ?_
  · filter_upwards [hq] with r hr
    exact (if_pos hr).symm
  · rw [tendsto_pi_nhds]
    intro x
    exact ((h x).differentiableAt (by norm_num)).hasFDerivAt.lim_real v

theorem C2.measurable_grad (h : C2 p f) (hf : Measurable f)
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), Measurable fun x => p x z) :
    Measurable (grad p f) :=
  measurable_of_re_im (h.dir_measurable hf hp 1) (h.dir_measurable hf hp Complex.I)

variable [TopologicalSpace X] [BorelSpace X] {μ : Measure X}

theorem Calculus.grad_measurable (a : Calculus μ p) (hp : ∀ z, Measurable fun x => p x z)
    (h : C2 p f) : Measurable (grad p f) :=
  h.measurable_grad (a.intrinsic _ h).1.measurable (Eventually.of_forall hp)

theorem Calculus.grad_star_ae_local (a : Calculus μ p)
    (hp : ∀ᶠ z in 𝓝 (0 : ℂ), Measurable fun x => p x z)
    (h : C2 p f) : AEStronglyMeasurable (fun x => star (grad p f x)) μ :=
  (Complex.continuous_conj.measurable.comp
    (h.measurable_grad (a.intrinsic _ h).1.measurable hp)).aestronglyMeasurable

theorem Calculus.grad_star_ae (a : Calculus μ p) (hp : ∀ z, Measurable fun x => p x z)
    (h : C2 p f) : AEStronglyMeasurable (fun x => star (grad p f x)) μ :=
  a.grad_star_ae_local (Eventually.of_forall hp) h

#print axioms C2.measurable_grad
#print axioms Calculus.grad_star_ae
end
end Bolza.Quasi.Surface
