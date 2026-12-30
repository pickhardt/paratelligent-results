import NFourier
import AFourier

/-! # The Fourier data of a quadratic differential
The deformation hypotheses ask for a Fourier expansion with its transport
equation on each of the 21 collars. All of it follows from the quadratic
differential φ dz² itself: φ is holomorphic on the half-plane, has weight four
along the axis, and |φ|² y⁴ is the energy density on the surface. -/
namespace Klein.Core.Cylinder
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : ℝ}

/-- A holomorphic quadratic differential whose energy density is f. -/
structure Quadratic (u : Lift L μ) (f : Ω → ℝ) where
  φ : ℂ → ℂ
  hol : DifferentiableOn ℂ φ {z | 0 < z.im}
  weight : ∀ z : ℂ, 0 < z.im → φ ((Real.exp L : ℂ)*z)*(Real.exp L : ℂ)^2 = φ z
  energy : ∀ z : ℍ, ‖φ z‖^2*z.im^4 = f (u.proj z)

theorem conj_deriv {f : ℂ → ℂ} {d z : ℂ} (h : HasDerivAt f d (conj z)) :
    HasDerivAt (fun w => conj (f (conj w))) (conj d) z := by
  have t := (hasDerivAt_iff_isLittleO.mp h).comp_tendsto (Complex.continuous_conj.tendsto z)
  apply hasDerivAt_iff_isLittleO.mpr
  refine Asymptotics.IsLittleO.of_norm_norm (t.norm_norm.congr (fun w => ?_) (fun w => ?_))
  · rw [←Complex.norm_conj]
    simp
  · rw [←Complex.norm_conj]
    simp

/-- The point at arclength s and distance r in the flat coordinate. -/
theorem point_flat (s r : ℝ) :
    (point s r : ℂ) = Complex.I*Complex.exp (conj (s+Strip.Holomorphic.height r*Complex.I)) := by
  have c : √(1+Real.sinh r^2) = Real.cosh r := by
    rw [show 1+Real.sinh r^2 = Real.cosh r^2 from (Real.cosh_sq' r).symm,
      Real.sqrt_sq (Real.cosh_pos r).le]
  have a : Real.cos (-Strip.Holomorphic.height r) = 1/Real.cosh r := by
    rw [Real.cos_neg,Strip.Holomorphic.height,Real.cos_arctan,c]
  have b : Real.sin (-Strip.Holomorphic.height r) = -(Real.sinh r/Real.cosh r) := by
    rw [Real.sin_neg,Strip.Holomorphic.height,Real.sin_arctan,c]
  have re : (conj ((s:ℂ)+Strip.Holomorphic.height r*Complex.I)).re = s := by simp
  have im : (conj ((s:ℂ)+Strip.Holomorphic.height r*Complex.I)).im = -Strip.Holomorphic.height r := by simp
  apply Complex.ext
  · change (point s r).re = _
    rw [Complex.I_mul_re,Complex.exp_im,re,im,b,point_re]; ring
  · change (point s r).im = _
    rw [Complex.I_mul_im,Complex.exp_re,re,im,a,point_im]; ring

namespace Quadratic
variable {u : Lift L μ} {f : Ω → ℝ} (q : Quadratic u f)

def flatten (ζ : ℂ) : ℂ :=
  conj ((Complex.I*Complex.exp (conj ζ))^2*q.φ (Complex.I*Complex.exp (conj ζ)))

theorem upper {ζ : ℂ} (h : ζ ∈ Strip.Holomorphic.band) : 0 < (Complex.I*Complex.exp ζ).im := by
  rw [Complex.I_mul_im,Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp h))

theorem periodic (hL : 0 < L) : Strip.Holomorphic.Periodic L q.flatten where
  pos := hL
  hol := by
    intro ζ h
    have m : conj ζ ∈ Strip.Holomorphic.band := by simpa [Strip.Holomorphic.band] using h
    have o : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have dφ := (q.hol _ (upper m)).differentiableAt (o.mem_nhds (upper m))
    have d : DifferentiableAt ℂ (fun w => (Complex.I*Complex.exp w)^2*q.φ (Complex.I*Complex.exp w))
        (conj ζ) :=
      DifferentiableAt.mul (by fun_prop)
        (DifferentiableAt.comp (conj ζ) dφ (by fun_prop : DifferentiableAt ℂ (fun w => Complex.I*Complex.exp w) (conj ζ)))
    exact (conj_deriv d.hasDerivAt).differentiableAt.differentiableWithinAt
  period := by
    intro ζ h
    have m : conj ζ ∈ Strip.Holomorphic.band := by simpa [Strip.Holomorphic.band] using h
    have w := q.weight _ (upper m)
    have e : Complex.I*Complex.exp (conj (ζ+L)) =
        (Real.exp L : ℂ)*(Complex.I*Complex.exp (conj ζ)) := by
      rw [map_add,Complex.conj_ofReal,Complex.exp_add,Complex.ofReal_exp]; ring
    unfold flatten
    rw [e,←w]; congr 1; ring

/-- The whole Fourier package of the collar argument. -/
def flat (hL : 0 < L) : Flat u f where
  F r s := q.flatten (s+Strip.Holomorphic.height r*Complex.I)
  smooth := by
    have c : Continuous (fun p : ℝ × ℝ => ((p.2:ℂ)+Strip.Holomorphic.height p.1*Complex.I)) := by
      have : Continuous Strip.Holomorphic.height := Real.continuous_arctan.comp Real.continuous_sinh
      fun_prop
    exact (q.periodic hL).hol.continuousOn.comp_continuous c
      (fun p => Strip.Holomorphic.line_mem (Strip.Holomorphic.height_lt p.1) p.2)
  localNorm r s := by
    have e := q.energy (point s r)
    rw [flatten,←point_flat,Complex.norm_conj,norm_mul,mul_pow,norm_pow,←e]
    have n : ‖(point s r : ℂ)‖ = Real.exp s := by
      rw [point_flat,norm_mul,Complex.norm_I,one_mul,Complex.norm_exp]; simp
    rw [n,point_im]
    have := (Real.cosh_pos r).ne'
    field_simp; ring
  a k r := Strip.Holomorphic.coeff L q.flatten k (Strip.Holomorphic.height r)
  parseval r := by
    have p := Strip.Holomorphic.parseval (q.periodic hL) (Strip.Holomorphic.height_lt r)
    rwa [intervalIntegral.integral_of_le hL.le,←integral_Icc_eq_integral_Ioc] at p
  cr k r := by
    convert Strip.Holomorphic.coeff_deriv (q.periodic hL) k r using 2
  mean := by
    have z : Strip.Holomorphic.height 0 = 0 := by simp [Strip.Holomorphic.height]
    have c := Strip.Holomorphic.line_continuous (q.periodic hL) (Strip.Holomorphic.height_lt 0)
    have i : Integrable (fun s : ℝ => q.flatten (s+Strip.Holomorphic.height 0*Complex.I))
        (volume.restrict (Ioc 0 L)) := (c.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [Strip.Holomorphic.coeff_mean,intervalIntegral.integral_of_le hL.le,Complex.smul_re,
      smul_eq_mul,one_div,inv_mul_eq_div]
    congr 1
    refine Eq.trans (Complex.reCLM.integral_comp_comm i).symm ?_
    exact integral_Icc_eq_integral_Ioc.symm

#print axioms flat
end Quadratic
end
end Klein.Core.Cylinder
