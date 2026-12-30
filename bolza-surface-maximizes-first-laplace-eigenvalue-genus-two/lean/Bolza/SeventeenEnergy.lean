import SeventeenBand
import SeventeenRegular
import SeventeenPaths

/-! # Energy and area on the signed quotient cylinder

The test is defined by a sum over actual preimages of the point on
the surface. Pair every lifted gradient with the gradient of this
whole sum. This is what accounts for the mixed terms at overlaps. -/
namespace Bolza.Tube.Immersion
open MeasureTheory Set Real
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [BorelSpace X]
    {ν : Measure X} {ℓ ξ d : ℝ} {chart : X → ℂ → X}
    (c : Immersion ν ℓ chart) (e : Eigenmode ξ)

omit [BorelSpace X] in
theorem cOne : COne chart (c.F e) (c.G e) := c.coord.regular c.fiber c.mem e

theorem int_sq : Integrable (fun x => (c.F e x)^2) ν := by
  have m := (c.coord.joint (c.cOne e)).1
  have h := (c.unfold_integral (fun y => e.profile y.2 * c.F e (c.p y))
    ((e.profile_C1.continuous.comp continuous_snd).mul m)).1
  rwa [c.square e] at h

omit [BorelSpace X] in
theorem along (s : Axis) :
    (∫ t in (-1:ℝ)..1, c.source e (s,t) * weight t) =
      ξ * (∫ t in (-1:ℝ)..1, c.target e (s,t) * weight t) := by
  have h := (c.coord.joint (c.cOne e)).2
  have i : Continuous (fun t : ℝ => (s,t)) := continuous_const.prodMk continuous_id'
  exact e.signed_weak (fun t => c.F e (c.p (s,t)))
    (fun t => ⟪c.coord.normal (s,t), c.G e (c.p (s,t))⟫_ℝ)
    (fun t _ => c.coord.along (c.cOne e) (s,t)) (h.comp i).continuousOn

theorem energy :
    Integrable (c.total (c.target e)) ν ∧
    (∫ x, ‖c.G e x‖^2 ∂ν) = ξ * ∫ x, c.total (c.target e) x ∂ν := by
  obtain ⟨j,k⟩ := c.coord.joint (c.cOne e)
  have dc := (contDiff_one_iff_deriv.mp e.profile_C1).2
  have m := c.unfold_integral (c.target e)
    (((e.profile_C1.continuous.comp continuous_snd).sub continuous_const).mul j)
  have n := c.unfold_integral (c.source e)
    (((dc.comp continuous_snd).div_const R).mul k)
  refine ⟨m.1, ?_⟩
  rw [← c.work e, n.2, m.2]
  simp only [c.along e, integral_const_mul]
  ring

theorem energy_le :
    (∫ y, ‖c.G e y‖^2 ∂ν) ≤
      ξ * ((∫ y, (c.F e y)^2 ∂ν) - e.a * ∫ y, c.F e y ∂ν) := by
  obtain ⟨i,k⟩ := c.energy e
  have i₂ := c.int_sq e
  have i₁ := (c.mass e).1.const_mul e.a
  rw [k, ← integral_const_mul e.a, ← integral_sub i₂ i₁]
  exact mul_le_mul_of_nonneg_left (integral_mono i (i₂.sub i₁) (c.target_le e)) e.pos.le

include c

include e in
theorem volume (gap : Poincare ν d chart) (h : ξ ≤ d) : 2 * π ≤ ℓ * sinh R := by
  have m := (c.mass e).2
  have ha := e.a_pos
  have p : 0 < 2 * π := by positivity
  have hp : 0 < ∫ y, c.F e y ∂ν := by
    rw [m]
    exact div_pos (mul_pos (mul_pos c.pos ha)
      (sinh_pos_iff.mpr (by norm_num [R]))) p
  have b := compare_mass e.pos h hp (integral_nonneg fun _ => sq_nonneg _)
    (gap _ _ (c.cOne e)) (c.energy_le e)
  rw [m, le_div_iff₀ p] at b
  apply le_of_mul_le_mul_left _ ha
  linarith only [b]

theorem length (gap : Poincare ν d chart) (high : 3.838878 ≤ d) : 2.745426 < ℓ := by
  obtain ⟨_,⟨m⟩⟩ := mode_exists
  exact numerical_systole c.pos (c.volume m gap (m.bound.le.trans high))

#print axioms cOne
#print axioms energy
#print axioms length
end
end Bolza.Tube.Immersion
