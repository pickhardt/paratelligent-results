import LBLength
import LBPair

/-! # Total boundary measure from the individual sides -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000


def interval := Set.Icc (-1:ℝ) 1
def length (s : Wall) := ∫ y in interval, density s y

theorem short (s : Wall) : length s ≤ 1 := by
  unfold length
  by_cases h : IntegrableOn (density s) interval
  · have v : ∀ᵐ y ∂volume.restrict interval, density s y ≤ 1/2 := by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=interval) measurableSet_Icc] with x hx
      exact density_small _ _ (abs_le.mpr hx)
    have c : IntegrableOn (fun _ => (1/2:ℝ)) interval volume := by
      apply integrableOn_const.mpr
      right
      exact measure_Icc_lt_top
    have q := integral_mono_ae h c v
    refine q.trans ?_
    rw [setIntegral_const,smul_eq_mul]
    norm_num [interval,measureReal_def,Real.volume_Icc]
  · rw [integral_undef h]; norm_num

structure Segments {B : Type} [MeasurableSpace B] (ν : Measure B) where
  coords : B ≃ Bank × ↥interval
  arclength : ∀ f : Bank → ℝ → ℝ, (∀ e, Continuous (f e)) →
    (∫ p, f (coords p).1 (coords p).2 ∂ν) =
      ∑ e : Bank, ∫ t in interval, density e.1 t * f e t

namespace Segments
variable {B : Type} [MeasurableSpace B] {ν : Measure B} (a : Segments ν)
def bank (p : B) := (a.coords p).1
def y (p : B) : ℝ := ((a.coords p).2).val
theorem range_y (p : B) : |a.y p| ≤ 1 := abs_le.mpr ((a.coords p).2).property
def face (p : B) : Face := (a.bank p).2.val
def wall (p : B) : Wall := (a.bank p).1

include a in
theorem total [IsFiniteMeasure ν] : ν.real Set.univ = ∑ j, length (number j).1 := by
  have h := a.arclength (fun _ _ => 1) (fun _ => continuous_const)
  simp only [integral_const,smul_eq_mul,mul_one] at h
  rw [h]
  exact (Equiv.sum_comp number (fun e => length e.1)).symm

#print axioms total
end Segments

end
end Klein.Stability.Tiles.Atlas

