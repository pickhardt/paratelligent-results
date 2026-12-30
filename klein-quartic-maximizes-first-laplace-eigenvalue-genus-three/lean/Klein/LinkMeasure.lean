import KAnalyticIdentification
import Mathlib.Data.Real.Pi.Bounds
import CertifiedColumn
import KDensityIntegral

/-! Pass from pointwise comparisons on the reference triangle to integrals.
The coordinates on X and the edge labels on B can vary from tile to tile.
The geometric comparisons are needed only almost everywhere. -/
namespace Klein
open Finset MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000
variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]
  (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure B) [IsFiniteMeasure ν]

private theorem atMostIntegral {f : X → ℝ} {t : ℝ} (hf : Integrable f μ)
    (h : ∀ᵐ x ∂μ, f x ≤ t) : (∫ x, f x ∂μ) ≤ μ.real Set.univ * t := by
  have a := integral_mono_ae hf (integrable_const t) h
  rw [integral_const, smul_eq_mul] at a
  exact a

structure SurfaceIntegrals (F R J : ℝ) where
  area : μ.real Set.univ = 8 * Real.pi
  length : ν.real Set.univ ≤ 504
  coord : X → KDensity.Point
  massInt : Integrable (fun x => KDensity.value (coord x)) μ
  mass : F^2 = ∫ x, KDensity.value (coord x) ∂μ
  residual : X → ℝ
  residualInt : Integrable (fun x => residual x ^ 2) μ
  residualNorm : R^2 = ∫ x, residual x ^ 2 ∂μ
  radial : ∀ᵐ x ∂μ, |residual x| ≤ Column.residualBound (coord x).r
  jumpSq : B → ℝ
  jumpInt : Integrable jumpSq ν
  jumpNorm : J^2 = ∫ x, jumpSq x ∂ν
  trace : ∀ᵐ x ∂ν, ∃ (b : Bool) (y : ℝ), |y| ≤ 1 ∧
    jumpSq x ≤ ∑ i ∈ range 8, ‖(Column.Trial.jumpFields b i).value b y‖^2

namespace SurfaceIntegrals
variable {μ ν} {F R J : ℝ} (s : SurfaceIntegrals μ ν F R J)
include s
omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem areaRange : 24 ≤ μ.real Set.univ ∧ μ.real Set.univ ≤ 32 := by
  rw [s.area]
  constructor <;> linarith only [Real.pi_gt_three, Real.pi_lt_four]

omit [IsFiniteMeasure ν] in
theorem density : F^2 = (KDensity.samples μ s.coord).eval KDensity.value := by
  rw [KDensity.samples_eval μ s.coord _ s.massInt, s.mass]

omit [IsFiniteMeasure ν] in
theorem volume (t : ℝ) (_ : 0 ≤ t) (h : ∀ r : ℝ, 0 ≤ r → r ≤ 0.301 →
    Column.residualBound r ≤ t) : R^2 ≤ μ.real Set.univ * t^2 := by
  rw [s.residualNorm]
  apply atMostIntegral μ s.residualInt
  filter_upwards [s.radial] with x hx
  have hr := hx.trans (h _ (s.coord x).nonneg (by
    convert (s.coord x).radius using 1
    norm_num))
  exact sq_le_sq.mpr (hr.trans (le_abs_self t))

omit [IsFiniteMeasure μ] in
theorem boundary (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ (b : Bool) (y : ℝ), |y| ≤ 1 →
    (∑ i ∈ range 8, ‖(Column.Trial.jumpFields b i).value b y‖^2) ≤ t) :
    J^2 ≤ 504*t := by
  rw [s.jumpNorm]
  refine (atMostIntegral ν s.jumpInt ?_).trans (mul_le_mul_of_nonneg_right s.length ht)
  filter_upwards [s.trace] with x hx
  obtain ⟨b,y,hy,k⟩ := hx
  exact k.trans (h b y hy)

#print axioms density
#print axioms volume
#print axioms boundary
end SurfaceIntegrals
end
end Klein
