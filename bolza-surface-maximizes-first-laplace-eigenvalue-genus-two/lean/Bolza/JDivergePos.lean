import IGreenSpectral
import NineteenMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Calculus.MeanValue

/-! # Positivity of the nonconstant modes

A small injective neighborhood at each center gives full support.
Vanishing energy therefore forces the continuous squared gradient to
vanish everywhere. A single surjective disk then proves constancy.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Poincare Poincare.Center Metric Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 17000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}

theorem const_of_grad_zero (c : Tube.Centered p) {f : X → ℝ} (hf : C2 p f)
    (h : ∀ x, grad p f x = 0) : ∃ a : ℝ, f = fun _ => a := by
  obtain ⟨x,onto⟩ := c.onto
  have d (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : HasFDerivAt (f ∘ p x) (0 : ℂ →L[ℝ] ℝ) z := by
    let u := fun w => 2 * transition c x z w
    have u0 : u z = 0 := by simp [u,transition,Tube.shift_zero]
    have du : DifferentiableAt ℝ u z :=
      ((shift_diff hz (phase c x z)).restrictScalars ℝ).const_mul _
    have e : HasFDerivAt (chart p f (p x z)) (0 : ℂ →L[ℝ] ℝ) (u z) := by
      rw [u0]
      have a := (hf.cOne (p x z)).2
      rw [h,map_zero] at a
      exact a
    have a := e.comp z du.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at a
    apply a.congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp only [Function.comp_apply,chart,Tube.scaled,u]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0),change c x hz hw]
  refine ⟨f (p x 0),?_⟩
  funext y
  obtain ⟨z,hz,rfl⟩ := onto y
  apply (convex_ball (0:ℂ) (1:ℝ)).is_const_of_fderivWithin_eq_zero
    (f:=f ∘ p x) (𝕜:=ℝ) _ _ hz (mem_ball_self one_pos)
  · exact fun w hw => (d w hw).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [fderivWithin_of_isOpen isOpen_ball hw,(d w hw).fderiv]

variable [MeasurableSpace X] {ν : Measure X}

theorem full_support (c : Tube.Centered p) (charts : ∀ x, Disk.Chart ν (p x)) :
    ν.IsOpenPosMeasure := by
  constructor
  rintro U o ⟨x,hx⟩ empty
  obtain ⟨S,hS,inj⟩ := c.move.locally_injective c.op x 0 (mem_ball_self one_pos)
  have hp : ContinuousAt (p x) 0 :=
    (charts x).cont.continuousAt (ball_mem_nhds _ one_pos)
  have pre : p x ⁻¹' U ∈ 𝓝 0 := hp.preimage_mem_nhds (o.mem_nhds (by rwa [c.center]))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hS (inter_mem pre (ball_mem_nhds (0:ℂ) one_pos)))
  have small : ball (0:ℂ) r ⊆ ball 0 1 := fun _ hw => (sub hw).2.2
  have z : ν (p x '' ball 0 r) = 0 := measure_mono_null
    (Set.image_subset_iff.mpr (fun _ hw => (sub hw).2.1)) empty
  rw [(charts x).area _ measurableSet_ball small (inj.mono (fun _ hw => (sub hw).1))] at z
  have ae := (lintegral_eq_zero_iff Disk.den_meas).mp z
  have no : ∀ᵐ w ∂volume, w ∉ ball (0:ℂ) r := by
    filter_upwards [(ae_restrict_iff' measurableSet_ball).mp ae] with w hw
    intro he
    have hb := small he
    rw [mem_ball,dist_zero_right] at hb
    have ha : 0 < 1-‖w‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hb (by decide))
    have hpos : 0 < ENNReal.ofReal (Disk.den w) := by unfold Disk.den; positivity
    exact hpos.ne' (hw he)
  exact (Measure.measure_pos_of_mem_nhds volume (ball_mem_nhds (0:ℂ) hr)).ne'
    (by simpa only [ae_iff,not_not,Set.setOf_mem_eq] using no)

variable [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure ν]

theorem Resolution.mode_pos (s : Resolution (area ν) p) (c : Tube.Centered p)
    (charts : ∀ x, Disk.Chart ν (p x)) (i : ℕ) : 0 < s.lam i := by
  letI : ν.IsOpenPosMeasure := full_support c charts
  letI : (area ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν
    (by positivity : ENNReal.ofReal (4 * Real.pi) ≠ 0)
  let d := s.integration ν
  refine lt_of_le_of_ne (d.nonneg i) ?_
  intro e
  have zero : (∫ x, ‖grad p (s.φ i) x‖^2 ∂area ν) = 0 := (d.mode_energy i).trans e.symm
  have cont := (s.calculus.intrinsic _ (s.smooth i)).2.1
  have ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (continuous_int cont)).mp zero
  have ge : ∀ x, grad p (s.φ i) x = 0 := by
    intro x
    simpa using congrFun (Measure.eq_of_ae_eq ae cont continuous_const) x
  obtain ⟨a,ha⟩ := const_of_grad_zero c (s.smooth i) ge
  have v := d.variance rfl (s.version i)
  rw [s.b.orthogonal.norm_eq_one,s.b.orthogonal.inner_eq_zero (Nat.succ_ne_zero i).symm,ha] at v
  simp at v

#print axioms Resolution.mode_pos
end
end Bolza.Quasi.Surface
