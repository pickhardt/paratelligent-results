import HScalarLocal
import WCircle

/-! # From the polar equation to the common spherical mean

For an eigenfunction on the unit disk the angular mean solves the
ordinary differential equation obtained by integrating out the angular
second derivative. This single local fact suffices. We normalize one
nonzero eigenfunction of the resolution at one point and prove that the
same factor works at all points for every eigenfunction. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Real Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000

def radialAverage (f : ℂ → ℝ) (s : ℝ) := Disk.average f (circleSq s)

theorem radialAverage_zero (f : ℂ → ℝ) : radialAverage f 0 = f 0 := by
  have h : circleSq 0 = 0 := by simp [circleSq]
  rw [radialAverage,h,Disk.average,Real.sqrt_zero,circleMap_zero_radius]
  simp only [Function.const_apply,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0)

structure RadialPair (lam : ℝ) (b v : ℝ → ℝ) : Prop where
  zero : v 0 = 0
  db : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt b (v s) s
  dv : ∀ s ∈ Ioc (0:ℝ) 1, HasDerivAt v (-lam*b s - cosh s / sinh s * v s) s
  cv : ContinuousOn v (Icc 0 1)

def DiskPolarEquation : Prop :=
  ∀ (lam : ℝ) (f : ℂ → ℝ), DiskEquation f (fun z => lam * f z) →
    ∃ v, RadialPair lam (radialAverage f) v

namespace RadialPair
variable {b v g w : ℝ → ℝ} {l : ℝ}

theorem scale (h : RadialPair l b v) (a : ℝ) :
    RadialPair l (fun x => a * b x) (fun x => a * v x) := by
  refine ⟨by simp [h.zero],fun s hs => (h.db s hs).const_mul a,?_,continuousOn_const.mul h.cv⟩
  intro s hs
  convert (h.dv s hs).const_mul a using 1
  ring

theorem unique (h : RadialPair l b v) (k : RadialPair l g w) (hl : 0 < l)
    (init : b 0 = g 0) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : b r = g r := by
  apply sub_eq_zero.mp
  apply radial_zero (b:=fun x => b x - g x) (v:=fun x => v x - w x) hl
    (sub_eq_zero.mpr init) (by simp [h.zero,k.zero])
    (fun s hs => (h.db s hs).sub (k.db s hs)) _ (h.cv.sub k.cv) r hr
  intro s hs
  convert (h.dv s hs).sub (k.dv s hs) using 1
  ring

end RadialPair

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {p : X → ℂ → X}

theorem Resolution.spherical_of_disk (s : Resolution μ p) (c : Tube.Centered p)
    (hl : 0 < s.lam 0) (e : DiskPolarEquation) : Nonempty (SphericalMean p (s.lam 0)) := by
  have law (f : X → ℝ) (hf : C2 p f) (he : ∀ x, lap p f x = s.lam 0 * f x) (x : X) :
      ∃ v, RadialPair (s.lam 0) (radialAverage (f ∘ p x)) v := by
    apply e
    have u := hf.on_disk c x
    rw [funext he] at u
    exact u
  have ne : ∃ o, s.φ 0 o ≠ 0 := by
    by_contra! h
    have z : s.b.fn (0+1) = 0 := by
      apply Lp.ext
      filter_upwards [s.version 0,Lp.coeFn_zero ℝ 2 μ] with x hx hz
      rw [hx,h x,hz]
      rfl
    have one := s.b.orthogonal.norm_eq_one (0+1)
    rw [z,norm_zero] at one
    exact zero_ne_one one
  obtain ⟨o,ho⟩ := ne
  obtain ⟨V,hV⟩ := law _ (s.smooth 0) (s.eigen 0) o
  let B (r : ℝ) := (s.φ 0 o)⁻¹ * radialAverage (s.φ 0 ∘ p o) r
  have initial : B 0 = 1 := by
    unfold B
    rw [radialAverage_zero,Function.comp_apply,c.center,inv_mul_cancel₀ ho]
  have normed := hV.scale (s.φ 0 o)⁻¹
  refine ⟨⟨B,_,initial,normed.zero,normed.db,normed.dv,normed.cv,?_⟩⟩
  intro f hf he x r hr
  obtain ⟨w,hw⟩ := law f hf he x
  exact hw.unique (normed.scale (f x)) hl
    (show radialAverage (f ∘ p x) 0 = f x * B 0 by
      rw [radialAverage_zero,Function.comp_apply,c.center,initial,mul_one]) r hr

#print axioms Resolution.spherical_of_disk
end
end Bolza.Quasi.Surface
