import HActive

/-! The normalized six-disk section is smooth at every center. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial Weight Poincare
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts) (d : DiskColumn p q.center q.mirrors)

omit [T2Space X] in
theorem blended (y : X) (z : ℂ) :
    q.blendChart d y z =
      4 * ((∑ i, q.factor y i z * q.component d y i z) / (q.mass (p y z) : ℂ)) :=
  Weight.normalized (fun i => q.term i (p y z))
    (fun i => d.piece i (q.point i (p y z))) (deriv (Center.transition centered y z) z ^ 2)

theorem blendChart_smooth (y : X) : ContDiffAt ℝ 1 (q.blendChart d y) 0 := by
  have terms (i : Fin 6) : ContDiffAt ℝ 1 (q.factor y i) 0 ∧
      ContDiffAt ℝ 1 (fun z => q.factor y i z * q.component d y i z) 0 := by
    by_cases h : y ∈ q.disk i '' Window.innerDisk
    · obtain ⟨a,b⟩ := q.active_piece d y i h
      exact ⟨b,b.mul (a.analytic.contDiffAt.restrict_scalars ℝ)⟩
    · have e := q.factor_off y i h
      refine ⟨contDiffAt_const.congr_of_eventuallyEq e,?_⟩
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [e] with z h'
      rw [h',zero_mul]
  have mass_smooth : ContDiffAt ℝ 1 (fun z => (q.mass (p y z) : ℂ)) 0 := by
    simp only [mass,Complex.ofReal_sum]
    exact ContDiffAt.sum (f := q.factor y) fun i _ => (terms i).1
  have n : (q.mass (p y 0) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (q.mass_ge _)).ne'
  have s : ContDiffAt ℝ 1 (fun z => ∑ i, q.factor y i z * q.component d y i z) 0 :=
    ContDiffAt.sum (f := fun i z => q.factor y i z * q.component d y i z)
      fun i _ => (terms i).2
  rw [show q.blendChart d y = _ from funext (q.blended d y)]
  simp only [div_eq_mul_inv]
  exact contDiffAt_const.mul (s.mul (mass_smooth.inv n))

end
end Bolza.Quasi.Surface.Layout
