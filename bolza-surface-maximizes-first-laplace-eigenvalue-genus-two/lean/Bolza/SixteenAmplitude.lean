import SixteenPhase

/-! # Recovering the mode from its phase

The Prüfer amplitude is the exponential of an integral, hence positive.
In the two components y = A cos θ and v = A sin θ, the phase and
amplitude equations give y' = -k v and v' = k y - (w'/w) v. The
friction term disappears after multiplying v by the weight w.
-/
namespace Bolza.Tube.Phase
open Set Real
noncomputable section
variable {k : ℝ} (p : Phase k)

def amplitude (x : ℝ) : ℝ :=
  exp (∫ t in (0:ℝ)..x, -friction t * sin (p.θ t)^2)

theorem amplitude_pos (x : ℝ) : 0 < p.amplitude x := exp_pos _

theorem amplitude_deriv (x : ℝ) :
    HasDerivAt p.amplitude (p.amplitude x * (-friction x * sin (p.θ x)^2)) x := by
  have h : Continuous (fun t => -friction t * sin (p.θ t)^2) :=
    friction_cont.neg.mul ((Real.continuous_sin.comp p.cont).pow 2)
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt).exp

private def y (x : ℝ) := p.amplitude x * cos (p.θ x)
private def v (x : ℝ) := p.amplitude x * sin (p.θ x)
private def q (x : ℝ) := -k * (weight x * p.v x)

private theorem dy (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt p.y (p.q x / weight x) x := by
  convert (p.amplitude_deriv x).mul (p.ode x hx).cos using 1
  rw [div_eq_iff (weight_pos x).ne']
  unfold q v rate turn
  ring

private theorem dv (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt p.v (k * p.y x - friction x * p.v x) x := by
  convert (p.amplitude_deriv x).mul (p.ode x hx).sin using 1
  calc
    _ = k * p.y x - friction x * p.v x * (sin (p.θ x)^2 + cos (p.θ x)^2) := by
      rw [sin_sq_add_cos_sq, mul_one]
    _ = _ := by
      unfold y v rate turn
      ring

private theorem dw (x : ℝ) :
    HasDerivAt weight (friction x * weight x) x := by
  rw [friction, div_mul_cancel₀ _ (weight_pos x).ne']
  unfold weight
  simpa only [mul_one, one_mul, mul_comm R] using ((hasDerivAt_id' x).const_mul R).cosh

private theorem dq (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivAt p.q (-(R^2 * (k^2 / R^2)) * (p.y x * weight x)) x := by
  convert ((dw x).mul (p.dv x hx)).const_mul (-k) using 1
  rw [mul_div_cancel₀ _ (show R^2 ≠ 0 by norm_num [R])]
  ring

private theorem node (endpt : p.θ 1 = π) (mono : StrictMonoOn p.θ (Icc (0:ℝ) 1)) :
    ∃ c ∈ Ioo (0:ℝ) 1, (∀ x ∈ Icc 0 c, 0 ≤ p.y x) ∧ (∀ x ∈ Icc c 1, p.y x ≤ 0) := by
  have half : π / 2 ∈ Ioo (p.θ 0) (p.θ 1) := by
    rw [p.init, endpt]
    exact ⟨pi_div_two_pos, half_lt_self pi_pos⟩
  obtain ⟨c,hc,hθ⟩ := intermediate_value_Ioo zero_le_one p.cont.continuousOn half
  have cc := Ioo_subset_Icc_self hc
  have range (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : p.θ x ∈ Icc 0 π :=
    ⟨p.init.symm.le.trans (mono.monotoneOn ⟨le_rfl,zero_le_one⟩ hx hx.1),
      (mono.monotoneOn hx ⟨zero_le_one,le_rfl⟩ hx.2).trans_eq endpt⟩
  have z : cos (p.θ c) = 0 := hθ ▸ cos_pi_div_two
  refine ⟨c,hc,?_,?_⟩
  · intro x hx
    have xx : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans cc.2⟩
    exact mul_nonneg (p.amplitude_pos x).le (z.symm.le.trans
      (strictAntiOn_cos.antitoneOn (range x xx) (range c cc) (mono.monotoneOn xx cc hx.2)))
  · intro x hx
    have xx : x ∈ Icc (0:ℝ) 1 := ⟨cc.1.trans hx.1,hx.2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (p.amplitude_pos x).le
      ((strictAntiOn_cos.antitoneOn (range c cc) (range x xx)
        (mono.monotoneOn cc xx hx.1)).trans_eq z)

/-- A phase running strictly from zero to π produces a Neumann mode
with a single change of sign. -/
theorem eigen (hk : 0 < k) (endpt : p.θ 1 = π) (mono : StrictMonoOn p.θ (Icc (0:ℝ) 1)) :
    Nonempty (Eigenmode (k^2 / R^2)) := by
  refine ⟨⟨p.y, p.q, div_pos (sq_pos_of_pos hk) (by norm_num [R]), p.dy, p.dq,
    ?_, ?_, ?_, ?_, p.node endpt mono⟩⟩
  · simp [q, v, p.init]
  · simp [q, v, endpt]
  · simpa [y, p.init] using p.amplitude_pos 0
  · simpa [y, endpt] using p.amplitude_pos 1

#print axioms eigen
end
end Bolza.Tube.Phase
