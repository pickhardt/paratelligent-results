import HUMaximum

/-! # Weak tests and the resolvent correction -/
namespace Klein.Core.Conformal
open MeasureTheory Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {t L : ℝ} (a : Conformal t L)

def size := sqrt (∫ p, a.v p^2 ∂a.μ)
def grad := sqrt (∫ p, a.g p^2 ∂a.μ)
def weight := sqrt (∫ p, a.e p * a.h p^2 ∂a.μ)
def main := 1/(1-(0.51*t)^2) * (∫ p, a.e p*a.Z p ∂a.μ)
def mixed := (2*a.grad*a.weight)/(1-0.51*t)
def u (i : ℕ) (s : ℝ) := a.v (a.path i s)
def total := ∑ i ∈ range 21, (∫ s, a.u i s ∂arc L)

theorem testU : alpha t*a.grad^2 + 2*(1-(0.51*t)^2)*a.size^2 ≤ 0.51*t^2*a.size := by
  have bu : (∫ p, a.e p * a.v p ∂a.μ) ≤ 0.51*t^2*a.size := by
    have e := energyCS (a.ie.const_mul ((0.51*t)^2)) a.iv a.iev
      (fun p => mul_nonneg (sq_nonneg _) (a.positive p)) (fun p => sq_nonneg _) (by
        intro p
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by
          rw [sq (a.e p)]
          exact mul_le_mul_of_nonneg_right (a.small p) (a.positive p)) (sq_nonneg _))
    rw [integral_const_mul,a.mass,← mul_pow,sqrt_sq (mul_nonneg a.k0 a.ht)] at e
    rw [show (0.51:ℝ)*t^2 = (0.51*t)*t by ring]
    exact e
  have el := integral_mono (a.ig.const_mul (alpha t)) a.iu a.ell
  rw [integral_const_mul] at el
  have co := integral_mono ((a.iv.const_mul (2*(1-(0.51*t)^2))).sub' a.iev) a.irv a.coercive
  rw [integral_sub (a.iv.const_mul _) a.iev,integral_const_mul] at co
  unfold grad size
  unfold size at bu
  rw [sq_sqrt (integral_nonneg (fun p => sq_nonneg _)),sq_sqrt (integral_nonneg (fun p => sq_nonneg _))]
  linarith only [el,co,bu,a.weakU]

theorem cross :
    (∫ p, a.D p ∂a.μ) - (∫ p, a.A p ∂a.μ) ≤ a.mixed := by
  let c := (1-0.51*t)/2
  have ic : Integrable (fun p => c*(a.D p - a.A p)) a.μ := (a.idot.sub' a.ia).const_mul _
  have e := energyCS a.ig a.iw ic (fun p => sq_nonneg _)
    (fun p => mul_nonneg (a.positive p) (sq_nonneg _)) (by
      intro p
      have q := pow_le_pow_left₀ a.k1.le (sub_le_sub_left (a.root p) 1) 2
      unfold c
      rw [mul_pow,div_pow]
      linarith only [a.distortion p,mul_le_mul_of_nonneg_right q (sq_nonneg (a.D p-a.A p))])
  rw [integral_const_mul,integral_sub a.idot a.ia] at e
  rw [mixed,le_div_iff₀ a.k1,grad,weight]
  unfold c at e
  linarith only [e]

theorem testZ : a.total ≤ a.main + a.mixed := by
  have re := integral_mono ((a.ivz.const_mul 2).sub' a.irz) (a.iez.const_mul (1/(1-(0.51*t)^2)))
    (fun p => by simpa only [mul_assoc] using a.residual p)
  rw [integral_sub (a.ivz.const_mul _) a.irz,integral_const_mul,integral_const_mul] at re
  unfold total u main
  rw [a.source]
  linarith only [a.weakZ,re,a.cross]

theorem average (w : a.Ω → ℝ) (hw : w = a.Z ∨ w = (fun p => (a.h p)^2))
    (h : ∀ p, 0 ≤ w p) (i : Integrable w a.μ) :
    6*(∫ p, a.e p * w p ∂a.μ) ≤ t^2*(0.51^2 * ∫ p, w p ∂a.μ) := by
  exact a.orbit.average a.evaluation (a.invariant w hw) h i

theorem potential : (1-(0.51*t)^2)*a.main ≤ 21*L*0.51^2/12*t^2 := by
  have h := a.average a.Z (Or.inl rfl) a.Zpos a.iz
  have m := a.constant
  simp only [arc_mass a.hL,sum_const,card_range,nsmul_eq_mul] at m
  norm_num at m
  rw [main,← mul_assoc,mul_one_div_cancel a.den.ne',one_mul]
  linarith only [h,congrArg (fun r => t^2*r) m]

theorem invariantZ : 6*a.weight^2 ≤ 0.51^2*26^2*t^2 := by
  have h := a.average _ (Or.inr rfl) (fun p => sq_nonneg _) a.ih
  have m : (∫ p, a.h p^2 ∂a.μ) ≤ 26^2 := by
    have z : 0 ≤ ∫ p, a.Z p^2 ∂a.μ := integral_nonneg fun _ => sq_nonneg _
    linarith only [z,a.dual]
  rw [weight,sq_sqrt (integral_nonneg (fun p => mul_nonneg (a.positive p) (sq_nonneg _)))]
  linarith only [h,mul_le_mul_of_nonneg_left m (sq_nonneg t)]

#print axioms testU
#print axioms testZ
end
end Klein.Core.Conformal
