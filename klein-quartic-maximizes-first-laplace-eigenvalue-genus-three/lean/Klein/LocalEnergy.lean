import Mirror

namespace Klein
set_option maxHeartbeats 2000000

/-- Integral data of the conformal correction. The PDE tested with u gives
the first energy inequality. Testing with z gives the main and mixed terms.
The three invariant measure bounds are supplied in integral form. -/
structure ConformalData (t k L : ℝ) where
  a : ℝ
  b : ℝ
  u : ℝ
  grad : ℝ
  weightedZ : ℝ
  main : ℝ
  mixed : ℝ
  integral : ℝ
  factor : a*(1+k) = 1-k
  conformal : b^2*(1-k^2) = 1
  b0 : 1 ≤ b
  grad0 : 0 ≤ grad
  main0 : 0 ≤ main
  mixed0 : 0 ≤ mixed
  integral0 : 0 ≤ integral
  z0 : 0 ≤ weightedZ
  testU : a*grad^2 + 2*(1-k^2)*u^2 ≤ 0.51*t^2*u
  testZ : integral ≤ main + mixed
  potential : (1-k^2)*main ≤ 21*L*0.51^2/12*t^2
  invariantZ : 6*weightedZ^2 ≤ 0.51^2*26^2*t^2
  cauchy : (1-k)*mixed ≤ 2*grad*weightedZ

namespace ConformalData
variable {t L : ℝ} (z : ConformalData t (0.51*t) L)

private theorem rootBound {x y : ℝ} (h : x^2 ≤ y^2) (p : 0 ≤ y) : x ≤ y := by
  by_contra! he
  linarith only [h,mul_pos (sub_pos.mpr he) (show 0 < x+y by linarith)]

theorem gradient (ht : 0 ≤ t) (hu : t ≤ 0.20) : z.grad ≤ 0.200794*t^2 := by
  have D : 0 < 1-(0.51*t)^2 := by linarith only [pow_le_pow_left₀ ht hu 2]
  have A : (1-(0.51*t)^2)*z.a = (1-0.51*t)^2 := by
    linarith only [congrArg (fun x => (1-0.51*t)*x) z.factor]
  have sub : 0.898 ≤ 1-0.51*t := by linarith
  have lower := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.898) sub 2
  apply rootBound _ (by linarith only [sq_nonneg t])
  linarith only [mul_le_mul_of_nonneg_left z.testU D.le,
    congrArg (fun x => x*z.grad^2) A,
    sq_nonneg (4*(1-(0.51*t)^2)*z.u - 0.51*t^2),
    mul_le_mul_of_nonneg_right lower (sq_nonneg z.grad),sq_nonneg (t^2)]

theorem integrated (ht : 0 ≤ t) (hu : t ≤ 0.20) (hL : L ≤ 3.936) :
    z.integral ≤ 2.29459*t^2 := by
  have main : z.main ≤ 1.81041*t^2 := by
    linarith only [z.potential,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hu 2) z.main0,
      mul_le_mul_of_nonneg_right hL (sq_nonneg t),sq_nonneg t]
  have wz : z.weightedZ ≤ 5.41338*t := by
    apply rootBound _ (by linarith only [ht])
    linarith only [z.invariantZ,sq_nonneg t]
  have mix : z.mixed ≤ 0.48418*t^2 := by
    linarith only [z.cauchy,mul_le_mul_of_nonneg_right hu z.mixed0,
      mul_le_mul (z.gradient ht hu) wz z.z0 (by linarith only [sq_nonneg t]),
      mul_le_mul_of_nonneg_right hu (sq_nonneg t),sq_nonneg t]
  linarith only [z.testZ,main,mix]

theorem bBound (ht : 0 ≤ t) (hu : t ≤ 0.20) : z.b ≤ 1.005243 := by
  apply rootBound _ (by norm_num)
  linarith only [z.conformal,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hu 2) (sq_nonneg z.b)]

theorem excess (ht : 0 ≤ t) (hu : t ≤ 0.20) : z.b-1 ≤ 0.13108*t^2 := by
  have e : 0.51^2*z.b^2 ≤ 0.13108*(z.b+1) := by
    have hb := z.bBound ht hu
    linarith only [hb,mul_le_mul_of_nonneg_right hb (show 0 ≤ z.b by linarith only [z.b0])]
  apply le_of_mul_le_mul_right _ (show 0 < z.b+1 by linarith only [z.b0])
  linarith only [z.conformal,mul_le_mul_of_nonneg_right e (sq_nonneg t)]

theorem factors (ht : 0 ≤ t) (hu : t ≤ 0.20) :
    z.b*(1+0.51*t) ≤ 1.10778 ∧ z.b/(2*(1-0.51*t)) ≤ 0.55972 := by
  constructor
  · linarith only [z.bBound ht hu,
      mul_le_mul_of_nonneg_left hu (show 0 ≤ z.b by linarith only [z.b0])]
  · apply (div_le_iff₀ (by linarith)).mpr
    linarith only [z.bBound ht hu,hu]
end ConformalData

#print axioms ConformalData.gradient
#print axioms ConformalData.integrated
#print axioms ConformalData.excess
end Klein
