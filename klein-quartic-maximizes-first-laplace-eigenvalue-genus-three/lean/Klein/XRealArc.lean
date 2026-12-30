import XBoost
import XSpeed
import WNormal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Real arclength in a disk diameter
After a motion puts the edge on the real axis, the hyperbolic
speed determines its derivative up to sign. A positive terminal
coordinate fixes this sign. Integrating the real logarithmic
coordinate then recovers the normalized point on the diameter. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Klein.Column
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 38000

namespace Diameter
variable (s : Wall) (T : Motion)

private theorem direction_unit (y : ℝ) : ‖unitDir s false y‖ = 1 := by
  have e : unitDir s true y = Complex.I * unitDir s false y := by
    fin_cases s <;> simp [unitDir,Slice.mirror,Slice.straight,Slice.circular,Slice.line,Slice.arc,
      Slice.rotate,←mul_assoc]
  have h : ‖unitDir s true y‖ = 1 := by
    change ‖dir s y‖ = 1
    have p := Radial.unit_normal s y
    unfold Radial.outward at p
    split at p <;> simpa using p
  rwa [e,norm_mul,Complex.norm_I,one_mul] at h

private theorem point_in (y : ℝ) (hy : y ∈ Atlas.interval) : ‖pt s y‖ < 1 :=
  (Atlas.radius s y (abs_le.mpr hy)).trans_lt (by norm_num)

private theorem point_cont : Continuous (pt s) :=
  continuous_iff_continuousAt.mpr fun y => (pt_diff s y).continuousAt

private theorem direction_cont : Continuous (unitDir s false) := by
  unfold unitDir
  fin_cases s <;> simp [Slice.mirror,Slice.straight,Slice.line,Slice.center,Slice.circular,
    Slice.arc,Slice.spiral,Slice.rotate] <;> fun_prop

private def coord (y : ℝ) := (T.atZ (pt s y)).re
private def velocity (y : ℝ) : ℂ :=
  ((‖Slice.speed s‖ / 2 : ℝ) • unitDir s false y) *
    (T.phase * (1-(‖T.origin‖^2:ℝ)) / T.den (pt s y)^2)

private theorem velocity_cont : ContinuousOn (fun y => (velocity s T y).re) Atlas.interval := by
  have d : Continuous (fun y => T.den (pt s y)) := by
    have z := point_cont s
    unfold Motion.den
    fun_prop
  apply Complex.continuous_re.comp_continuousOn
  exact (continuous_const.smul (direction_cont s)).continuousOn.mul
    (continuousOn_const.div (d.pow 2).continuousOn
      (fun y h => pow_ne_zero 2 (T.den_ne (point_in s y h))))

private theorem motion_diff (y : ℝ) (hy : y ∈ Atlas.interval) :
    HasDerivAt (T.atZ ∘ pt s) (velocity s T y) y :=
  ((T.jac (point_in s y hy)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y (pt_diff s y)

private theorem coord_diff (y : ℝ) (hy : y ∈ Atlas.interval) :
    HasDerivAt (coord s T) (velocity s T y).re y :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (motion_diff s T y hy)

private theorem coord_cont : ContinuousOn (coord s T) Atlas.interval :=
  fun y hy => (coord_diff s T y hy).continuousAt.continuousWithinAt

private theorem coord_lt (y : ℝ) (hy : y ∈ Atlas.interval) : |coord s T y| < 1 :=
  (Complex.abs_re_le_norm _).trans_lt (T.maps (point_in s y hy))

private theorem velocity_norm (y : ℝ) (hy : y ∈ Atlas.interval) :
    ‖velocity s T y‖ = Atlas.density s y * factor (T.atZ (pt s y)) := by
  have h : factor (pt s y) ≠ 0 := by linarith only [(Atlas.conformal s y (abs_le.mpr hy)).1]
  have n : ‖T.phase * (1-(‖T.origin‖^2:ℝ)) / T.den (pt s y)^2‖ = T.scaleAt (pt s y) := by
    rw [Motion.scaleAt,norm_div,norm_mul,norm_pow,T.unit,one_mul,
      ←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos T.gap]
  have m : factor (T.atZ (pt s y)) = T.scaleAt (pt s y) * factor (pt s y) := by
    rw [factor,factor,T.boundaryScale (point_in s y hy)]
    ring
  rw [velocity,norm_mul,n,norm_smul,direction_unit,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Atlas.density,m]
  field_simp
  ring

private theorem velocity_ne (y : ℝ) (hy : y ∈ Atlas.interval) : ‖velocity s T y‖ ≠ 0 := by
  rw [velocity_norm s T y hy]
  have p : 0 < Atlas.density s y := sideWeight_pos ((s,brightOf 0),⟨y,hy⟩)
  have t := T.maps (point_in s y hy)
  have m : 0 < factor (T.atZ (pt s y)) := by
    rw [factor]
    nlinarith only [t,norm_nonneg (T.atZ (pt s y))]
  exact (mul_pos p m).ne'

variable (a : T.atZ (pt s (-1)) = 0)
    (r : ∀ y ∈ Atlas.interval, (T.atZ (pt s y)).im = 0)
    (p : 0 < (T.atZ (pt s 1)).re)

include r in
private theorem coord_real (y : ℝ) (hy : y ∈ Atlas.interval) :
    (coord s T y : ℂ) = T.atZ (pt s y) := by
  simpa only [r y hy,Complex.ofReal_zero,zero_mul,add_zero,coord] using
    Complex.re_add_im (T.atZ (pt s y))

include r in
private theorem velocity_real (y : ℝ) (hy : y ∈ Set.Ioo (-1:ℝ) 1) :
    |(velocity s T y).re| = ‖velocity s T y‖ := by
  have m := Set.Ioo_subset_Icc_self hy
  have e : T.atZ ∘ pt s =ᶠ[𝓝 y] fun x => (coord s T x : ℂ) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
    exact (coord_real s T r x (Set.Ioo_subset_Icc_self hx)).symm
  have q := ((coord_diff s T y m).ofReal_comp.congr_of_eventuallyEq e).unique (motion_diff s T y m)
  exact (Complex.norm_real _).symm.trans (congrArg norm q)

include a r p in
private theorem velocity_pos (y : ℝ) (hy : y ∈ Set.Ioo (-1:ℝ) 1) :
    0 < (velocity s T y).re := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (coord s T) (fun t => (velocity s T t).re)
    (by norm_num : (-1:ℝ) < 1) (coord_cont s T)
    (fun t ht => coord_diff s T t (Set.Ioo_subset_Icc_self ht))
  have k : 0 < (velocity s T x).re := by
    rw [e,coord,coord,a,Complex.zero_re,sub_zero]
    exact div_pos p (by norm_num)
  by_contra! f
  obtain ⟨u,hu,b⟩ := isPreconnected_Ioo.intermediate_value hy hx
    ((velocity_cont s T).mono Set.Ioo_subset_Icc_self) (show (0:ℝ) ∈
      Set.Icc (velocity s T y).re (velocity s T x).re from ⟨f,k.le⟩)
  apply velocity_ne s T u (Set.Ioo_subset_Icc_self hu)
  change (velocity s T u).re = 0 at b
  rw [←velocity_real s T r u hu,b,abs_zero]

private def distance (y : ℝ) :=
  Real.log (1 + coord s T y) - Real.log (1 - coord s T y)

private theorem distance_diff (y : ℝ) (hy : y ∈ Atlas.interval) :
    HasDerivAt (distance s T) ((velocity s T y).re / (1+coord s T y) -
      (-(velocity s T y).re) / (1-coord s T y)) y := by
  have n := abs_lt.mp (coord_lt s T y hy)
  have c := coord_diff s T y hy
  exact ((c.const_add 1).log (by linarith)).sub ((c.const_sub 1).log (by linarith))

include a r p in
private theorem distance_speed (y : ℝ) (hy : y ∈ Set.Ioo (-1:ℝ) 1) :
    HasDerivAt (distance s T) (Atlas.density s y) y := by
  have hy' := Set.Ioo_subset_Icc_self hy
  have e := velocity_norm s T y hy'
  rw [←velocity_real s T r y hy,abs_of_pos (velocity_pos s T a r p y hy),factor,
    ←coord_real s T r y hy',Complex.norm_real,Real.norm_eq_abs,sq_abs] at e
  have n := abs_lt.mp (coord_lt s T y hy')
  have h₁ : 1 + coord s T y ≠ 0 := by linarith
  have h₂ : 1 - coord s T y ≠ 0 := by linarith
  convert distance_diff s T y hy' using 1
  rw [e]
  field_simp
  ring

private theorem density_cont : ContinuousOn (Atlas.density s) Atlas.interval := by
  unfold Atlas.density
  apply ContinuousOn.div continuousOn_const
  · have d := point_cont s
    unfold factor
    fun_prop
  · intro y hy
    linarith only [(Atlas.conformal s y (abs_le.mpr hy)).1]

include a r p in
private theorem distance_eq (y : ℝ) (hy : y ∈ Atlas.interval) :
    (∫ t in (-1:ℝ)..y, Atlas.density s t) = distance s T y := by
  have m : Set.Icc (-1:ℝ) y ⊆ Atlas.interval := Set.Icc_subset_Icc_right hy.2
  have c : ContinuousOn (distance s T) Atlas.interval :=
    fun t ht => (distance_diff s T t ht).continuousAt.continuousWithinAt
  have h : distance s T (-1) = 0 := by simp [distance,coord,a]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1 (c.mono m)
      (fun t ht => distance_speed s T a r p t ⟨ht.1,ht.2.trans_le hy.2⟩)
      (((density_cont s).mono m).intervalIntegrable_of_Icc hy.1),h,sub_zero]

private theorem cayley_distance (y : ℝ) (hy : y ∈ Atlas.interval) :
    cayley (Real.exp (distance s T y)) = (coord s T y : ℂ) := by
  have n := abs_lt.mp (coord_lt s T y hy)
  have h₁ : 0 < 1 + coord s T y := by linarith
  have h₂ : 0 < 1 - coord s T y := by linarith
  rw [distance,Real.exp_sub,Real.exp_log h₁,Real.exp_log h₂,cayley,←Complex.ofReal_one,
    ←Complex.ofReal_sub,←Complex.ofReal_add,←Complex.ofReal_div]
  apply congrArg Complex.ofReal
  rw [div_eq_iff (by positivity)]
  field_simp
  ring
end Diameter

open Diameter in
theorem real_arc (s : Wall) (T : Motion) (a : T.atZ (pt s (-1)) = 0)
    (r : ∀ y ∈ Atlas.interval, (T.atZ (pt s y)).im = 0)
    (p : 0 < (T.atZ (pt s 1)).re) (y : ℝ) (h : y ∈ Atlas.interval) :
    T.atZ (pt s y) = cayley (Real.exp (∫ t in (-1:ℝ)..y, Atlas.density s t)) := by
  rw [distance_eq s T a r p y h,cayley_distance s T y h,coord_real s T r y h]

#print axioms real_arc
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
