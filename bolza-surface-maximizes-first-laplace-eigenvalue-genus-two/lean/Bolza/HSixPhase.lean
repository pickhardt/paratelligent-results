import HSixMirror
import WStokesShift
import TwentyAxesAngular

/-! # A common tangent on the mirror lenses

Intertwine the two changes of center at an arbitrary point of the
reference disk. Differentiating in a hyperbolic unit direction gives
the three frame identities, including the moving circular frame.
-/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Filter Metric Topology Tube Poincare Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

def axisScale (z : ℂ) : ℂ := ((1 - ‖z‖^2) / 2 : ℝ)

theorem axisScale_gap (z : ℂ) : axisScale z = gap z / 2 := by
  simp [axisScale,gap,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem axisScale_ne {z : ℂ} (hz : ‖z‖ < 1) : axisScale z ≠ 0 := by
  rw [axisScale_gap]
  exact div_ne_zero (gap_ne hz) (by norm_num)

private theorem intertwine (i : Fin 3) (T : ℂ → ℂ) (z : ℂ)
    (hz : z ∈ ball (0:ℂ) 1) (ht : T z ∈ ball (0:ℂ) 1) (diff : DifferentiableAt ℝ T z)
    (cov : ∀ v, ‖v‖ < 1 → q.mirrors.g i (p q.center v) = p q.center (T v)) :
    transition centered q.center (T z) ∘ T =ᶠ[𝓝 z]
      q.mirrorGerm.A i (p q.center z) ∘ transition centered q.center z := by
  let y := p q.center z
  let u := transition centered q.center z
  let v := transition centered q.center (T z)
  have tu : Tendsto u (𝓝 z) (𝓝 0) := by
    have t : ContinuousAt u z := (shift_diff hz _).continuousAt
    simpa only [u,transition,shift_zero] using t.tendsto
  have tv : Tendsto v (𝓝 (T z)) (𝓝 0) := by
    have t : ContinuousAt v (T z) := (shift_diff ht _).continuousAt
    simpa only [v,transition,shift_zero] using t.tendsto
  have ta := diff.continuousAt.tendsto
  have tb : Tendsto (q.mirrorGerm.A i y) (𝓝 0) (𝓝 0) := by
    simpa using (q.mirrorGerm.A i y).continuous.tendsto 0
  obtain ⟨e,h₀,k⟩ := centered.op (q.mirrors.g i y)
  have inj : Set.InjOn (p (q.mirrors.g i y)) e.source := k ▸ e.injOn
  have n := e.open_source.mem_nhds h₀
  filter_upwards [tu.eventually (ball_mem_nhds (0:ℂ) one_pos),(tv.comp ta).eventually n,
    (tb.comp tu).eventually n,isOpen_ball.mem_nhds hz,ta.eventually (isOpen_ball.mem_nhds ht)]
    with w ey m l hw htw
  refine inj m l ?_
  change p (q.mirrors.g i (p q.center z)) (v (T w)) = p (q.mirrors.g i y) (q.mirrorGerm.A i y (u w))
  rw [← q.mirror_action i y (u w) (by simpa only [mem_ball,dist_zero_right] using ey)]
  change _ = q.mirrors.g i (p (p q.center z) (transition centered q.center z w))
  rw [cov z (by rwa [mem_ball,dist_zero_right] at hz),change centered q.center hz hw,
    cov w (by rwa [mem_ball,dist_zero_right] at hw)]
  exact change centered q.center ht htw

private theorem shift_tangent {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (r w : ℂ) :
    fderiv ℝ (shift z r) z w = r / gap z * w := by
  rw [((shift_diff hz r).hasFDerivAt.restrictScalars ℝ).fderiv,← deriv_shift hz]
  exact fderiv_eq_deriv_mul

theorem phase_map (i : Fin 3) (T : ℂ → ℂ) (z : ℂ)
    (hz : ‖z‖ < 1) (ht : ‖T z‖ < 1) (diff : DifferentiableAt ℝ T z)
    (cov : ∀ v, ‖v‖ < 1 → q.mirrors.g i (p q.center v) = p q.center (T v)) :
    q.mirrorGerm.A i (p q.center z) (phase centered q.center z) =
      phase centered q.center (T z) * (fderiv ℝ T z (axisScale z) / axisScale (T z)) := by
  have mz : z ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right]
  have mt : T z ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right]
  let A := q.mirrorGerm.A i (p q.center z)
  let r := phase centered q.center z
  let s := phase centered q.center (T z)
  have e : shift (T z) s ∘ T =ᶠ[𝓝 z] A ∘ shift z r := q.intertwine i T z mz mt diff cov
  have k := congrArg (fun L : ℂ →L[ℝ] ℂ => L (axisScale z)) (e.fderiv_eq (𝕜:=ℝ))
  rw [fderiv_comp z ((shift_diff mt s).restrictScalars ℝ) diff,
    fderiv_comp z A.differentiableAt ((shift_diff mz r).restrictScalars ℝ),A.hasFDerivAt.fderiv] at k
  change fderiv ℝ (shift (T z) s) (T z) (fderiv ℝ T z (axisScale z)) =
    A (fderiv ℝ (shift z r) z (axisScale z)) at k
  have h : r / gap z * axisScale z = (1/2:ℝ) • r := by
    rw [axisScale_gap,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    have g := gap_ne hz
    field_simp
  rw [shift_tangent mt,shift_tangent mz,h,map_smul,Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at k
  change A r = s * (fderiv ℝ T z (axisScale z) / axisScale (T z))
  rw [axisScale_gap (T z)]
  calc
    _ = 2 * ((1/2:ℂ) * A r) := by ring
    _ = _ := by rw [← k]; ring

theorem phase_flip (z : ℂ) (hz : ‖z‖ < 1) :
    q.mirrorGerm.A 0 (p q.center z) (phase centered q.center z) =
      phase centered q.center (star z) := by
  have e : fderiv ℝ (star : ℂ → ℂ) z (axisScale z) = axisScale (star z) := by
    change fderiv ℝ Complex.conjCLE z _ = _
    rw [Complex.conjCLE.fderiv]
    change star (axisScale z) = _
    rw [axisScale,axisScale,norm_star]
    exact Complex.conj_ofReal _
  rw [q.phase_map 0 star z hz (star_inside hz) Complex.conjCLE.differentiableAt q.lift.flip,
    e,div_self (axisScale_ne (star_inside hz)),mul_one]

theorem phase_turn (z : ℂ) (hz : ‖z‖ < 1) :
    q.mirrorGerm.A 1 (p q.center z) (phase centered q.center z) =
      phase centered q.center (spin z) * Angular.phase := by
  have d : HasDerivAt spin Angular.phase z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul Angular.phase
  have e : fderiv ℝ spin z (axisScale z) = Angular.phase * axisScale (spin z) := by
    rw [(d.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv,
      show axisScale (spin z) = axisScale z by rw [axisScale,axisScale,norm_spin],← d.deriv]
    exact fderiv_eq_deriv_mul
  rw [q.phase_map 1 spin z hz (spin_inside hz) (d.differentiableAt.restrictScalars ℝ) q.lift.rot,
    e,mul_div_cancel_right₀ _ (axisScale_ne (spin_inside hz))]

theorem phase_cross (z : ℂ) (hz : ‖z‖ < 1) :
    q.mirrorGerm.A 2 (p q.center z) (phase centered q.center z) =
      phase centered q.center (circle z) * (fderiv ℝ circle z (axisScale z) / axisScale (circle z)) := by
  apply q.phase_map 2 circle z hz (circle_inside hz) _ q.lift.cross
  have c : DifferentiableAt ℝ (fun w : ℂ => star w) z := Complex.conjCLE.differentiableAt
  unfold circle
  simp only [div_eq_mul_inv]
  exact (c.const_sub _).mul (((c.const_mul _).const_sub _).inv (circle_den hz))

#print axioms phase_flip
#print axioms phase_turn
#print axioms phase_cross
end
end Bolza.Quasi.Surface.Layout
