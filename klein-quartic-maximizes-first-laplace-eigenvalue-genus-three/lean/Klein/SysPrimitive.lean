import SysExp
import QuadAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace Klein.Sys
open Real Quad
set_option maxHeartbeats 2000000

/-- The Horner derivative, retaining a trailing zero. -/
def der : Poly → Poly
  | [] => []
  | _::p => plus p (0::der p)

theorem hasDeriv (p : Poly) (x : ℝ) : HasDerivAt (ev p) (ev (der p) x) x := by
  induction p with
  | nil => simpa [ev,der] using (hasDerivAt_const x (0:ℝ))
  | cons a p ih =>
    rw [der,evalPlus,ev,show ev (a::p) = (fun t => (a:ℝ) + t * ev p t) by funext t; rw [ev]]
    simpa using ((hasDerivAt_id' x).mul ih).const_add (a:ℝ)

theorem one (p : Poly) : ev p 1 = p.sum := by
  induction p <;> simp_all [ev]

theorem zero (p : Poly) : ev p 0 = p.headD 0 := by
  cases p <;> simp [ev]

noncomputable def moment (p : Poly) := ∫ x in (0:ℝ)..1, ev p x * cosh (R*x)
private noncomputable def primitive (a b : Poly) (x : ℝ) :=
  ev a x * sinh (R*x) + ev b x * cosh (R*x)

/-- A proof certificate consists of two integer polynomials and a
denominator. The two differential identities are checked on coefficients. -/
def Certificate (p a b : Poly) (d u v : ℤ) : Prop :=
  plus (sc 1000000 (der a)) (sc 1879296 b) = sc 0 b ∧
  plus (sc 1000000 (der b)) (sc 1879296 a) = sc (1000000*d) p ∧
  a.sum = u ∧ b.sum = v ∧ b.headD 0 = 0 ∧ 0 < d

instance certDec (p a b : Poly) (d u v : ℤ) : Decidable (Certificate p a b d u v) := by
  unfold Certificate
  infer_instance

private theorem primitiveDeriv {p a b : Poly} {d u v : ℤ}
    (c : Certificate p a b d u v) (x : ℝ) :
    HasDerivAt (primitive a b) ((d:ℝ) * (ev p x * cosh (R*x))) x := by
  have h := congrArg (fun q => ev q x) c.1
  have k := congrArg (fun q => ev q x) c.2.1
  simp only [evalPlus,evalSc] at h k
  push_cast at h k
  have l : HasDerivAt (fun t : ℝ => R*t) R x := by
    simpa using (hasDerivAt_id' x).const_mul R
  convert ((hasDeriv a x).mul l.sinh).add ((hasDeriv b x).mul l.cosh) using 1
  have a0 : ev (der a) x + R * ev b x = 0 := by unfold R; linarith
  have b0 : ev (der b) x + R * ev a x = d * ev p x := by unfold R; linarith
  linarith only [congrArg (fun w => w * sinh (R*x)) a0,congrArg (fun w => w * cosh (R*x)) b0]

theorem value {p a b : Poly} {d u v : ℤ} (c : Certificate p a b d u v) :
    (d:ℝ) * moment p = (u:ℝ) * sinh R + (v:ℝ) * cosh R := by
  have h : Continuous (fun t : ℝ => (d:ℝ) * (ev p t * cosh (R*t))) :=
    continuous_const.mul ((continuous_iff_continuousAt.mpr fun t => (hasDeriv p t).continuousAt).mul
      (continuous_cosh.comp (continuous_const.mul continuous_id')))
  rw [moment,← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitiveDeriv c t)
      (h.intervalIntegrable _ _)]
  simp [primitive,one,zero,c.2.2.1,c.2.2.2.1,c.2.2.2.2.1]
  simpa using c.2.2.2.2.1

#print axioms value
end Klein.Sys
