import HUEnergy

/-! # Conformal correction on the 21 core paths

The trace consists of the very same arclength integrals used in
`Core.Trial`. Both pointwise bounds follow from the extrema of the
solution of the curvature equation.
-/
namespace Klein.Core.Conformal
open MeasureTheory Real Finset Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000

variable {t L : ℝ} (a : Conformal t L)

def z : ConformalData t (0.51*t) L where
  a := alpha t
  b := beta t
  u := a.size
  grad := a.grad
  weightedZ := a.weight
  main := a.main
  mixed := a.mixed
  integral := a.total
  factor := div_mul_cancel₀ _ (by linarith only [a.k0])
  conformal := by rw [a.beta_sq,div_mul_cancel₀ _ a.den.ne']
  b0 := a.one_le_beta
  grad0 := sqrt_nonneg _
  main0 := mul_nonneg (one_div_nonneg.mpr a.den.le) (integral_nonneg
    (fun p => mul_nonneg (a.positive p) (a.Zpos p)))
  mixed0 := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _))
    (sqrt_nonneg _)) a.k1.le
  integral0 := sum_nonneg fun i _ => integral_nonneg fun s => a.low (a.path i s)
  z0 := sqrt_nonneg _
  testU := a.testU
  testZ := a.testZ
  potential := a.potential
  invariantZ := a.invariantZ
  cauchy := (mul_div_cancel₀ _ a.k1.ne').le

theorem trace : ∑ i ∈ range 21, (∫ s, a.u i s ∂arc L) = a.z.integral := rfl

theorem smooth (i : ℕ) (hi : i ∈ range 21) :
    ContinuousOn (a.u i) (Icc 0 L) := a.along i hi

theorem bound (i : ℕ) (_hi : i ∈ range 21) (s : ℝ) (_hs : s ∈ Icc 0 L) :
    0 ≤ a.u i s ∧ exp (a.u i s) ≤ a.z.b :=
  ⟨a.low _,a.high_exp _⟩

#print axioms z
#print axioms trace
#print axioms bound
end
end Klein.Core.Conformal
