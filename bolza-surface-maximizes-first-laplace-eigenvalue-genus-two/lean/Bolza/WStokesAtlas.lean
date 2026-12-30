import WStokesLocal

/-! # Stokes' theorem as a single geometric input

The recentering derivative sends the chart at a point to the chart
centered at the image of z. Its scale is fixed by the hyperbolic metric.
A coefficient of weight n transforms by its nth power. Stokes applies
only to C¹ coefficients of weight one. -/
namespace Bolza.Poincare
open Complex MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

structure Atlas (μ : Measure X) where
  p : X → ℂ → X
  tangent : X → ℂ → ℂ
  metric : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ),
    metricInv z * tangent x z * conj (tangent x z) = metricInv 0
  stokes : ∀ ω : X → ℂ → ℂ, (∀ x, ContDiffAt ℝ 1 (ω x) 0) →
    (∀ x, ∀ᶠ z in 𝓝 (0:ℂ), ω x z = tangent x z * ω (p x z) 0) →
    Integrable (fun x => (lower (ω x) 0).re) μ ∧
      (∫ x, (lower (ω x) 0).re ∂μ) = 0

namespace Atlas
variable (a : Atlas μ) {f g : X → ℂ → ℂ}

structure Form (n : ℕ) (f : X → ℂ → ℂ) : Prop where
  smooth : ∀ x, ContDiffAt ℝ 1 (f x) 0
  change : ∀ x, ∀ᶠ z in 𝓝 (0:ℂ), f x z = a.tangent x z ^ n * f (a.p x z) 0

private theorem flux_regular {u v : ℂ → ℂ}
    (hu : ContDiffAt ℝ 1 u 0) (hv : ContDiffAt ℝ 1 v 0) :
    ContDiffAt ℝ 1 (flux1 u v) 0 :=
  hu.mul (conjCLE.contDiff.contDiffAt.comp 0 hv)

private theorem metric_regular : ContDiffAt ℝ 1 metricInv 0 := by
  have g : ContDiffAt ℝ 1 gap 0 :=
    contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)
  exact (g.mul g).mul contDiffAt_const

theorem first (hf : a.Form 1 f) (hg : a.Form 0 g) :
    a.Form 1 (fun x => flux1 (f x) (g x)) where
  smooth x := flux_regular (hf.smooth x) (hg.smooth x)
  change x := by
    filter_upwards [hf.change x,hg.change x] with z u v
    simp only [flux1,u,v,pow_zero,pow_one,one_mul,mul_assoc]

theorem second (hf : a.Form 2 f) (hg : a.Form 1 g) :
    a.Form 1 (fun x => flux2 (f x) (g x)) where
  smooth x := metric_regular.mul (flux_regular (hf.smooth x) (hg.smooth x))
  change x := by
    filter_upwards [hf.change x,hg.change x,a.metric x] with z u v m
    simp only [flux2,flux1,u,v,pow_one,map_mul]
    rw [← m]
    ring

theorem equal {ω : X → ℂ → ℂ} (h : a.Form 1 ω) {u v : X → ℝ}
    (pair : ∀ᵐ x ∂μ, (lower (ω x) 0).re = u x - v x) (hv : Integrable v μ) :
    Integrable u μ ∧ (∫ x, u x ∂μ) = ∫ x, v x ∂μ := by
  have e := a.stokes ω h.smooth (fun x => by simpa only [pow_one] using h.change x)
  have eq : u =ᵐ[μ] (fun x => (lower (ω x) 0).re + v x) := by
    filter_upwards [pair] with x hx
    rw [hx,sub_add_cancel]
  refine ⟨(e.1.add hv).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_add e.1 hv,e.2,zero_add]

theorem equal' {ω : X → ℂ → ℂ} (h : a.Form 1 ω) {u v : X → ℝ}
    (pair : ∀ᵐ x ∂μ, (lower (ω x) 0).re = u x - v x) (hu : Integrable u μ) :
    Integrable v μ ∧ (∫ x, v x ∂μ) = ∫ x, u x ∂μ := by
  have e := a.stokes ω h.smooth (fun x => by simpa only [pow_one] using h.change x)
  have eq : v =ᵐ[μ] (fun x => u x - (lower (ω x) 0).re) := by
    filter_upwards [pair] with x hx
    rw [hx,sub_sub_cancel]
  refine ⟨(hu.sub e.1).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_sub hu e.1,e.2,sub_zero]

#print axioms first
#print axioms second
#print axioms equal
end Atlas
end
end Bolza.Poincare
