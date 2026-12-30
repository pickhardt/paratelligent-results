import FifteenInput
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The affine chart for the canonical map

The squared modulus of the second coordinate on the unit sphere
is r²/(1+r²). Its differential supplies the full radial Jacobian.
Rotation of the affine chart preserves Euclidean area. -/
namespace Bolza.Crossing.Stereo
open Real MeasureTheory Set
noncomputable section
set_option maxHeartbeats 1600000

def coord (r : ℝ) := r^2/(1+r^2)

theorem chart_image : coord '' Ioi 0 = Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨r,hr,rfl⟩
    have hp : 0 < r := hr
    unfold coord
    exact ⟨by positivity,(div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  · rintro ⟨ht,htu⟩
    have hp : 0 < 1-t := sub_pos.mpr htu
    have h : 0 < t/(1-t) := by positivity
    refine ⟨√(t/(1-t)), Real.sqrt_pos.mpr h, ?_⟩
    unfold coord
    rw [Real.sq_sqrt h.le,div_eq_iff (by positivity)]
    field_simp

theorem chart_inj : InjOn coord (Ioi 0) := by
  intro x hx y hy eq
  have xp : 0 < x := hx
  have yp : 0 < y := hy
  unfold coord at eq
  have h := (div_eq_div_iff (by positivity) (by positivity)).mp eq
  nlinarith

theorem chart_diff (r : ℝ) :
    HasDerivAt coord (2*r/(1+r^2)^2) r := by
  have d := (hasDerivAt_id' r).pow 2
  convert d.div (d.const_add 1) (by positivity) using 1
  norm_num
  ring

theorem substitution (g : ℝ → ℝ) :
    (∫ t in (0:ℝ)..1, g t) = ∫ r in Ioi 0, 2*r/(1+r^2)^2 * g (coord r) := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← chart_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun r _ => (chart_diff r).hasDerivWithinAt) chart_inj g]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hp : 0 < r := hr
  dsimp only
  rw [abs_of_pos (by positivity),smul_eq_mul]

theorem rotation (b : ℂ) (hb : ‖b‖ = 1) (g : ℂ → ℂ) :
    (∫ z : ℂ, g (b*z)) = ∫ z, g z := by
  have h : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; norm_num)
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => b*z
      invFun := fun z => b⁻¹*z
      left_inv := inv_mul_cancel_left₀ h
      right_inv := mul_inv_cancel_left₀ h
      map_add' := fun _ _ => mul_add .. 
      map_smul' := by intros; simp [Complex.real_smul]; ring
      norm_map' := by intro z; change ‖b*z‖ = ‖z‖; rw [norm_mul,hb,one_mul] }
  exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g

theorem radial (g : ℝ → ℝ) :
    (∫ z : ℂ, (1/π) * ((1/(1+‖z‖^2)^2) * g (coord ‖z‖))) = ∫ t in (0:ℝ)..1, g t := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  let h (r : ℝ) := r * ((1/π) * ((1/(1+r^2)^2) * g (coord r)))
  have he : (∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-π) π, h p.1) =
      (2*π) * ∫ r in Ioi 0, h r := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, integral_fun_fst h,
      smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioo,
      show π - -π = 2 * π by ring, max_eq_left (by positivity)]
  trans ∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-π) π, h p.1
  · apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    dsimp only
    rw [Complex.norm_polarCoord_symm,abs_of_pos (show 0 < p.1 from hp.1)]
    rfl
  rw [he,← integral_const_mul, substitution]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r _
  dsimp only [h]
  field_simp [Real.pi_ne_zero]
  ring

#print axioms radial
#print axioms substitution
#print axioms rotation
end
end Bolza.Crossing.Stereo

/-! # Deriving the sphere law from Euclidean area in the canonical chart

Write x = v/u. The Jacobian density of x cancels the square of the
first section's norm twice. A factor of two in the denominator accounts
for the two sheets. Only the Euclidean change of variables is used here.
-/
namespace Bolza.Crossing
open MeasureTheory Real Stereo
noncomputable section
set_option maxHeartbeats 2600000

variable {X : Type} [MeasurableSpace X] {ν : Measure X}

namespace JetPair
variable (P : JetPair ν)
def affine (p : X) := P.u 1 0 p / P.u 0 0 p
def jac (p : X) := ‖B 1 P.u 0 1 p‖^2 / (2*‖P.u 0 0 p‖^4)

theorem jac_nonneg (x : X) : 0 ≤ P.jac x := by unfold jac; positivity

theorem U_affine {p : X} (hp : P.u 0 0 p ≠ 0) :
    P.U p = ‖P.u 0 0 p‖^2 * (1 + ‖P.affine p‖^2) := by
  have ne := norm_ne_zero_iff.mpr hp
  unfold U affine
  rw [norm_div]
  field_simp

theorem rho_affine {p : X} (hp : P.u 0 0 p ≠ 0) :
    P.rho p = P.jac p * (1/(1+‖P.affine p‖^2)^2) := by
  rw [rho,jac,P.U_affine hp]
  simp only [mul_pow, show (‖P.u 0 0 p‖^2)^2 = ‖P.u 0 0 p‖^4 by ring, div_eq_mul_inv, mul_inv_rev]
  ring

theorem radial_affine {p : X} (hp : P.u 0 0 p ≠ 0) :
    ‖P.direction 1 p‖^2 = coord ‖P.affine p‖ := by
  have ne := norm_ne_zero_iff.mpr hp
  have h : 0 ≤ P.U p := by unfold U; positivity
  rw [direction,norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt h,P.U_affine hp,coord,affine,norm_div]
  field_simp

def unitLift (z : ℂ) := (1:ℂ)/(Real.sqrt (1+‖z‖^2) : ℂ)

theorem unitLift_cont : Continuous unitLift := by
  apply continuous_const.div
  · fun_prop
  · intro x
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.sqrt_pos.mpr (by positivity)).ne'

theorem lifted {p : X} (hp : P.u 0 0 p ≠ 0) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ P.direction 0 p = a * unitLift (P.affine p) ∧
      P.direction 1 p = a * (P.affine p * unitLift (P.affine p)) := by
  have ne := norm_ne_zero_iff.mpr hp
  refine ⟨P.u 0 0 p / (‖P.u 0 0 p‖:ℂ),?_,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self ne]
  all_goals
    rw [direction,P.U_affine hp,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),
      Complex.ofReal_mul,unitLift]
  · simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · rw [← (show P.u 0 0 p * P.affine p = P.u 1 0 p from mul_div_cancel₀ _ hp)]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
end JetPair

structure CanonicalArea (P : JetPair ν) : Prop where
  measurable : ∀ i, Measurable (P.u i 0)
  regular : ∀ᵐ p ∂ν, P.u 0 0 p ≠ 0
  jac_meas : Measurable P.jac
  area : (ν.withDensity fun p => ENNReal.ofReal (P.jac p)).map P.affine =
    ENNReal.ofReal (1 / π) • (volume : Measure ℂ)

namespace CanonicalArea
open JetPair
variable {P : JetPair ν} (a : CanonicalArea P)
include a

theorem transfer {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) (hg : Continuous g) :
    (∫ p, P.jac p • g (P.affine p) ∂ν) = (1 / π) • ∫ z : ℂ, g z := by
  have m : Measurable P.affine := (a.measurable 1).div (a.measurable 0)
  have h := integral_map (μ:=ν.withDensity fun p => ENNReal.ofReal (P.jac p))
    m.aemeasurable hg.aestronglyMeasurable
  rw [a.area,integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    integral_withDensity_eq_integral_toReal_smul a.jac_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (P.jac_nonneg _)] using h.symm

theorem radial (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ p, P.rho p * g (‖P.direction 1 p‖^2) ∂ν) = ∫ t in (0:ℝ)..1, g t := by
  let f := fun z : ℂ => 1/(1+‖z‖^2)^2 * g (coord ‖z‖)
  have c : Continuous f := by
    unfold f coord
    have ct : Continuous (fun z : ℂ => ‖z‖^2) := by fun_prop
    have cl : Continuous (fun z : ℂ => 1 + ‖z‖^2) := continuous_const.add ct
    have cw : Continuous (fun z : ℂ => 1/(1+‖z‖^2)^2) := continuous_const.div (cl.pow 2) (fun x => by positivity)
    exact cw.mul (hg.comp (ct.div cl (fun x => by positivity)))
  rw [← Stereo.radial,integral_const_mul]
  refine Eq.trans ?_ (a.transfer f c)
  apply integral_congr_ae
  filter_upwards [a.regular] with p hp
  rw [P.rho_affine hp,P.radial_affine hp,mul_assoc]
  rfl

theorem complex_transfer (g : ℂ → ℂ → ℂ) (hg : Continuous (Function.uncurry g))
    (hi : ∀ a : ℂ, ‖a‖ = 1 → ∀ z w, g (a*z) (a*w) = g z w)
    (b : ℂ) :
    (∫ p, (P.rho p:ℂ) * g (P.direction 0 p) (b * P.direction 1 p) ∂ν) =
    (1/π : ℝ) • ∫ z : ℂ, ((1/(1+‖z‖^2)^2 : ℝ) : ℂ) *
      g (unitLift z) (b * (z * unitLift z)) := by
  let f := fun z : ℂ => ((1/(1+‖z‖^2)^2 : ℝ) : ℂ) *
    g (unitLift z) (b * (z * unitLift z))
  have c : Continuous f := by
    have cw : Continuous (fun z : ℂ => 1/(1+‖z‖^2)^2) := continuous_const.div (by fun_prop) (fun x => by positivity)
    have cg : Continuous (fun z : ℂ => (unitLift z, b * (z * unitLift z))) :=
      unitLift_cont.prodMk (continuous_const.mul (continuous_id.mul unitLift_cont))
    exact (Complex.continuous_ofReal.comp cw).mul (hg.comp cg)
  refine Eq.trans ?_ (a.transfer f c)
  apply integral_congr_ae
  filter_upwards [a.regular] with p hp
  obtain ⟨r,hr,h₀,h₁⟩ := P.lifted hp
  rw [P.rho_affine hp,h₀,h₁,mul_left_comm b r,hi r hr,Complex.ofReal_mul,mul_assoc,
    Complex.real_smul]


theorem law : AreaLaw P := by
  refine ⟨a.measurable,a.radial,?_⟩
  intro g hg hi b hb
  have h := a.complex_transfer g hg hi 1
  simp only [one_mul] at h
  rw [a.complex_transfer g hg hi b,h]
  congr 1
  rw [← rotation b hb (fun z => ((1/(1+‖z‖^2)^2 : ℝ) : ℂ) *
    g (unitLift z) (z * unitLift z))]
  simp only [unitLift,norm_mul,hb,one_mul,mul_assoc]

#print axioms transfer
#print axioms law
end CanonicalArea
end
end Bolza.Crossing
