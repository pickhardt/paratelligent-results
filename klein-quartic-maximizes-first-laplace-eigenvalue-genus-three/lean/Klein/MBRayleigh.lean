import MBCoframe
import MBUniform
import MBGreen

/-! # Rayleigh principle for the deformed surface

Apply the variational principle to the ordinary metric in coordinates.
The target orthonormal components are computed by matrix inversion. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


open Real Coframe
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}
  {m : S → ℂ} {a : DiskAtlas μ} {d : Differential a m}
  {t eig : ℝ} {T : Tests S}

namespace Uniformizer
variable (b : Uniformizer d)
def density (x : S) := area (exp (b.u x)) (m x)
def value (T : Tests S) (f : S → ℝ) (x : S) := dual (exp (b.u x)) (m x) (T.grad f x)

/-- Lower bound for the quotient of nonzero mean-zero scalar tests. -/
def Rayleigh (T : Tests S) (eig : ℝ) :=
  ∀ f ∈ T.smooth, (∫ x, b.density x * f x ∂μ) = 0 →
    0 < (∫ x, b.density x * (f x)^2 ∂μ) →
    eig ≤ (∫ x, dirichlet (exp (b.u x)) (m x) (T.grad f x) ∂μ) /
      (∫ x, b.density x * (f x)^2 ∂μ)

variable (cm : Continuous m) (sm : ∀ x, ‖m x‖ < 1)
include sm in
theorem density_eq (x : S) : b.density x = (b.metric sm).jac x :=
  area_eq _ _

include sm cm in
theorem continuous_value (f : S → ℝ) (u : f ∈ T.smooth) :
    Continuous (b.value T f) := by
  have v := T.grad_cont u
  have z (x : S) : ((exp (b.u x)*(1-‖m x‖^2):ℝ):ℂ) ≠ 0 := by
    have s : 0 < 1-‖m x‖^2 := by nlinarith only [sm x,norm_nonneg (m x)]
    exact_mod_cast (mul_pos (exp_pos (b.u x)) s).ne'
  exact (v.sub (cm.mul (Complex.continuous_conj.comp v))).div
    (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp b.continuous).mul
      (continuous_const.sub (cm.norm.pow 2)))) z

include sm in
theorem inequality (r : b.Rayleigh T eig) (f : S → ℝ) (h : f ∈ T.smooth)
    (hf : (∫ x, (b.metric sm).jac x * f x ∂μ) = 0) :
    eig * (∫ x, (b.metric sm).jac x * (f x)^2 ∂μ) ≤
      ∫ x, (b.metric sm).jac x * ‖b.value T f x‖^2 ∂μ := by
  have pos (x : S) : 0 ≤ (b.metric sm).jac x :=
    mul_nonneg (sq_nonneg _) (by nlinarith only [sm x,norm_nonneg (m x)])
  have u := integral_nonneg (μ:=μ) (fun x => mul_nonneg (pos x) (sq_nonneg (f x)))
  rcases u.eq_or_lt with z | p
  · rw [← z,mul_zero]
    exact integral_nonneg fun x => mul_nonneg (pos x) (sq_nonneg _)
  · have k := r f h
    simp_rw [b.density_eq sm] at k
    refine ((le_div_iff₀ p).mp (k hf p)).trans_eq ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
      (coefficient (exp_pos _) (sm x) _).trans
        (congrArg (fun y => y * ‖b.value T f x‖^2) (b.density_eq sm x)))

variable [IsFiniteMeasure μ]
def frame (area : μ.real Set.univ = 8*π) (mass : (∫ y, ‖m y‖^2 ∂μ) = t^2)
    (r : b.Rayleigh T eig) : CoFrame μ t eig where
  m := m
  cm := cm
  metric := b.metric sm
  disk := d.centered cm mass
  l2 := mass
  volume := b.volume sm area
  smooth f := f ∈ T.smooth
  grad := T.grad
  target := b.value T
  one := T.one
  constant := T.one_zero
  shift f hf k := ⟨(T.shift hf k).1,by unfold value; rw [(T.shift hf k).2]⟩
  cont f hf := ⟨T.continuous _ hf,T.grad_cont hf,b.continuous_value cm sm f hf⟩
  pull f _ x := inverse (exp_pos _) (sm x) _
  gap := b.inequality sm r

#print axioms inequality
#print axioms frame
end Uniformizer
end
end Klein.Stability.ComplexTest
