import HScalarLocal
import GWeakSobolev

/-! # The fixed-disk elliptic estimate suffices for every marked surface

The only analytic estimate here is point evaluation at the origin
on a single Poincaré disk. The embedded chart and its area formula
give the same constant for all centers of the surface. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

def diskL2 (f : ℂ → ℝ) : ℝ :=
  √(4*π*(∫ z in Disk.patch 0.41, Disk.den z * (f z)^2))

def DiskSobolev : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ u v : ℂ → ℝ, DiskEquation u v →
    ‖u 0‖ ≤ K * (diskL2 v + diskL2 u)

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}

theorem diskL2_le (x : X) (ch : Disk.Chart ν (p x)) (s : PeriodDisk.BolzaSystole p)
    (u : C(X,ℝ)) : diskL2 (u ∘ p x) ≤ ‖ContinuousMap.toLp 2 (area ν) ℝ u‖ := by
  let f : ℂ → ℝ := fun z => (u (p x z))^2
  have cont : ContinuousOn f (Metric.ball 0 1) :=
    (u.continuous.comp_continuousOn ch.cont).pow 2
  obtain ⟨hi,e⟩ := ch.integral (b:=0.41) (by norm_num) (by norm_num) (s.embedded x) cont
  have le : ∀ y, Disk.extend (p x) 0.41 f y ≤ (u y)^2 := by
    intro y
    by_cases h : y ∈ p x '' Disk.patch 0.41
    · obtain ⟨z,hz,rfl⟩ := h
      rw [Disk.extend_apply (s.embedded x) _ hz]
    · rw [Disk.extend,indicator_of_not_mem h]
      exact sq_nonneg _
  apply (Real.sqrt_le_iff.mpr ⟨norm_nonneg _,?_⟩)
  rw [Green.lp_integral_sq,area,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 4*π)
  exact e.ge.trans (integral_mono hi (continuous_int (u.continuous.pow 2)) le)

theorem sobolev_of_disk (c : Tube.Centered p) (ch : ∀ x, Disk.Chart ν (p x))
    (s : PeriodDisk.BolzaSystole p) (h : DiskSobolev) : Green.SobolevEstimate (area ν) p := by
  obtain ⟨K,hK,b⟩ := h
  refine ⟨K,hK,?_⟩
  intro u v hu hv
  refine (ContinuousMap.norm_le u ?_).mpr ?_
  · positivity
  intro x
  have eq : DiskEquation (u ∘ p x) (v ∘ p x) := by
    change DiskEquation (u ∘ p x) ((v : X → ℝ) ∘ p x)
    rw [show (v : X → ℝ) = lap p u from funext hv]
    exact hu.on_disk c x
  have a := b _ _ eq
  rw [Function.comp_apply,c.center] at a
  exact a.trans (mul_le_mul_of_nonneg_left
    (add_le_add (diskL2_le x (ch x) s v) (diskL2_le x (ch x) s u)) hK.le)

#print axioms diskL2_le
#print axioms sobolev_of_disk
end
end Bolza.Quasi.Surface
