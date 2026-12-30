import Mathlib.Data.Complex.ExponentialBounds
import WTestsBase
import SixteenPolar
import EighteenCircles

/-! # Polar integration on an embedded hyperbolic unit ball

In Poincaré coordinates the squared radius at distance r is
(cosh r - 1)/(cosh r + 1). Substitution in the Euclidean polar
formula produces the density sinh r for geometric area. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

def circleSq (r : ℝ) := (cosh r - 1)/(cosh r + 1)

private theorem circleRange {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    circleSq r ∈ Icc (0:ℝ) 0.41 := by
  have a := Real.one_le_cosh r
  have h : cosh r ≤ cosh 1 := Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg hr.1,abs_one]; exact hr.2)
  have k : cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_one_lt_d9,Real.exp_le_one_iff.mpr (by norm_num : -(1:ℝ) ≤ 0)]
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_le_iff₀ (by positivity : 0 < cosh r + 1)).mpr (by linarith)⟩

private theorem average_den (f : ℂ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Disk.average (fun z => Disk.den z * f z) r =
    (1/(π*(1-r)^2))*Disk.average f r := by
  unfold Disk.average Disk.den
  simp only [norm_circleMap_zero,sq_abs,Real.sq_sqrt hr,intervalIntegral.integral_const_mul]
  ring

theorem circle_polar {f : ℂ → ℝ} (hf : ContinuousOn f (ball 0 1)) :
    IntervalIntegrable (fun r => sinh r * Disk.average f (circleSq r)) volume 0 1 ∧
    2*π*(∫ r in (0:ℝ)..1, sinh r * Disk.average f (circleSq r)) =
      4*π*(∫ z in Disk.patch (circleSq 1), Disk.den z * f z) := by
  have a := circleRange (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
  have small : circleSq 1 < 1 := a.2.trans_lt (by norm_num)
  have cont : Continuous circleSq := by
    unfold circleSq
    exact Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity
  have map : MapsTo circleSq (Icc 0 1) (Icc 0 0.41) := fun _ h => circleRange h
  have cc := (Disk.average_cont hf (by norm_num : (0:ℝ) ≤ 0.41) (by norm_num)).comp
    cont.continuousOn map
  refine ⟨(continuous_sinh.continuousOn.mul cc).intervalIntegrable_of_Icc (by norm_num),?_⟩
  let d (r : ℝ) := (sinh r * (cosh r + 1) - (cosh r - 1)*sinh r)/(cosh r+1)^2
  have deriv (r : ℝ) (_ : r ∈ uIcc (0:ℝ) 1) : HasDerivAt circleSq (d r) r :=
    ((Real.hasDerivAt_cosh r).sub_const 1).div ((Real.hasDerivAt_cosh r).add_const 1)
      (by dsimp; positivity)
  have cd : Continuous d := by
    unfold d
    exact Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity
  have ci : ContinuousOn (Disk.average (fun z => Disk.den z * f z)) (circleSq '' uIcc 0 1) := by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact (Disk.average_cont (Disk.den_cont.mul hf) (by norm_num : (0:ℝ) ≤ 0.41)
      (by norm_num)).mono map.image_subset
  have sub := intervalIntegral.integral_comp_mul_deriv' deriv cd.continuousOn ci
  rw [show circleSq 0 = 0 by simp [circleSq]] at sub
  rw [Disk.patch,Disk.polar a.1 small (Disk.den_cont.mul hf),← sub,← mul_assoc,
    ← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
  simp only [Function.comp_apply]
  rw [average_den f (circleRange hr).1]
  have e : 1 - circleSq r = 2 / (cosh r + 1) := by
    unfold circleSq
    field_simp
    ring
  rw [e]
  unfold d
  field_simp
  ring

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {p : X → ℂ → X}

def circleRegion (p : X → ℂ → X) (x : X) := p x '' Disk.patch (circleSq 1)

theorem chart_polar (sys : PeriodDisk.BolzaSystole p) (x : X)
    (chart : Disk.Chart ν (p x)) (f : C(X,ℝ)) :
    IntervalIntegrable (fun r => sinh r * Disk.average (f ∘ p x) (circleSq r)) volume 0 1 ∧
    2*π*(∫ r in (0:ℝ)..1, sinh r * Disk.average (f ∘ p x) (circleSq r)) =
      ∫ z in circleRegion p x, f z ∂area ν := by
  have hf := f.continuous.comp_continuousOn chart.cont
  have a := circleRange (right_mem_Icc.mpr (by norm_num : (0:ℝ) ≤ 1))
  have small : circleSq 1 < 1 := a.2.trans_lt (by norm_num)
  have hi := (sys.embedded x).mono (Disk.patch_mono a.2)
  have e := (chart.integral a.1 small hi hf).2
  have hm : MeasurableSet (circleRegion p x) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      (chart.cont.mono (Disk.patch_small small))).isClosed.measurableSet
  have he : Disk.extend (p x) (circleSq 1) (f ∘ p x) = (circleRegion p x).indicator f := by
    funext y
    by_cases hy : y ∈ circleRegion p x
    · obtain ⟨z,hz,rfl⟩ := hy
      rw [Disk.extend_apply hi _ hz,indicator_of_mem (show p x z ∈ circleRegion p x from mem_image_of_mem _ hz)]
      rfl
    rw [indicator_of_not_mem hy]
    exact indicator_of_not_mem hy _
  obtain ⟨u,v⟩ := circle_polar hf
  refine ⟨u,?_⟩
  rw [v,← e,he,area,← integral_indicator hm,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul]

#print axioms chart_polar
end
end Bolza.Quasi.Surface
