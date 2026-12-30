import HScalarTrace
import HScalarInt
import WCirclePolar

/-! # Geodesic polar coordinates in the Poincaré disk

Use a signed radius to differentiate through the origin. The radial
scale is K and the angular scale is sinh(t) K. -/
namespace Bolza.Quasi.Surface.PolarDisk
open Filter Topology Metric Real
open Complex (I)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000

def R (t : ℝ) := sinh t / (cosh t + 1)
def K (t : ℝ) := 1 / (cosh t + 1)
def E (θ : ℝ) := circleMap 0 1 θ
def J (θ : ℝ) := I * E θ
def P (t θ : ℝ) := R t • E θ

theorem dR (t : ℝ) : HasDerivAt R (K t) t := by
  unfold R K
  convert (hasDerivAt_sinh t).div ((hasDerivAt_cosh t).add_const 1)
    (by dsimp; positivity) using 1
  field_simp
  linarith only [congrArg (fun z => z * (cosh t + 1)) (cosh_sq_sub_sinh_sq t)]

theorem dK (t : ℝ) : HasDerivAt K (-K t * R t) t := by
  unfold R K
  convert (hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_cosh t).add_const 1)
    (by dsimp; positivity) using 1
  field_simp
  ring_nf
  simp

theorem dE (θ : ℝ) : HasDerivAt E (J θ) θ := by
  rw [J,mul_comm]
  exact hasDerivAt_circleMap 0 1 θ

theorem dJ (θ : ℝ) : HasDerivAt J (-E θ) θ := by
  have h := (dE θ).const_mul I
  rw [J,← mul_assoc,Complex.I_mul_I,neg_one_mul] at h
  exact h

theorem unitE (θ : ℝ) : ‖E θ‖ = 1 := by simp [E,norm_circleMap_zero]

theorem Rsq (t : ℝ) : R t ^ 2 = circleSq t := by
  unfold R circleSq
  field_simp
  linarith only [congrArg (fun z => z * (cosh t + 1)) (cosh_sq_sub_sinh_sq t)]

theorem scale (t : ℝ) : R t = sinh t * K t := by unfold R K; ring

theorem gap (t : ℝ) : 1 - R t ^ 2 = 2 * K t := by
  rw [Rsq,circleSq,K]
  field_simp
  ring

theorem Kpos (t : ℝ) : 0 < K t := by unfold K; positivity

theorem normP (t θ : ℝ) : ‖P t θ‖^2 = R t ^ 2 := by
  rw [P,norm_smul,unitE,mul_one,Real.norm_eq_abs,sq_abs]

theorem insideP (t θ : ℝ) : P t θ ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right]
  nlinarith only [normP t θ,gap t,Kpos t]

theorem positiveP {t : ℝ} (h : 0 ≤ t) (θ : ℝ) :
    P t θ = circleMap 0 (Real.sqrt (circleSq t)) θ := by
  have r : 0 ≤ R t := by
    rw [scale]
    exact mul_nonneg (sinh_nonneg_iff.mpr h) (Kpos t).le
  rw [← Rsq,Real.sqrt_sq r,P,E,Complex.real_smul,circleMap_zero,circleMap_zero,
    Complex.ofReal_one,one_mul]

theorem Pr (t θ : ℝ) : HasDerivAt (fun r => P r θ) (K t • E θ) t :=
  (dR t).smul_const _

theorem Pa (t θ : ℝ) : HasDerivAt (P t) (R t • J θ) θ :=
  (dE θ).const_smul _

theorem cE : Continuous E := continuous_iff_continuousAt.mpr fun x => (dE x).continuousAt
theorem cJ : Continuous J := continuous_iff_continuousAt.mpr fun x => (dJ x).continuousAt
theorem cR : Continuous R := continuous_iff_continuousAt.mpr fun x => (dR x).continuousAt
theorem cK : Continuous K := continuous_iff_continuousAt.mpr fun x => (dK x).continuousAt
theorem cP : Continuous (Function.uncurry P) :=
  (cR.comp continuous_fst).smul (cE.comp continuous_snd)

theorem Eperiod : E (2*π) = E 0 := by
  simpa only [zero_add] using periodic_circleMap 0 1 0

theorem Jperiod : J (2*π) = J 0 := by rw [J,Eperiod]; rfl

theorem Pperiod (t : ℝ) : P t (2*π) = P t 0 := by rw [P,Eperiod]; rfl

#print axioms insideP
#print axioms positiveP
end
end Bolza.Quasi.Surface.PolarDisk
