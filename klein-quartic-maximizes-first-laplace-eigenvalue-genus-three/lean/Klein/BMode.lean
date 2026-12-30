import BShoot

namespace Klein.Sys.Shooting
open Real Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

/-! The logarithmic amplitude and the normal flux. -/
theorem primitive_deriv {h : ℝ → ℝ} (c : Continuous h) (x : ℝ) :
    HasDerivAt (fun s => ∫ t in (0:ℝ)..s, h t) (h x) x :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

namespace Phase
variable {k : ℝ} (p : Phase k)
def rate (x : ℝ) := -tau x * sin (p.f x)^2
def amp (x : ℝ) := exp (∫ t in (0:ℝ)..x, p.rate t)
def y (x : ℝ) := p.amp x * cos (p.f x)
def flux (x : ℝ) := -k * cosh x * p.amp x * sin (p.f x)

theorem ampDeriv (t : ℝ) : HasDerivAt p.amp (p.amp t * p.rate t) t :=
  (primitive_deriv (cont_tau.neg.mul ((continuous_sin.comp p.cont).pow 2)) t).exp

theorem contAmp : Continuous p.amp :=
  continuous_iff_continuousAt.mpr fun t => (p.ampDeriv t).continuousAt
theorem contY : Continuous p.y := p.contAmp.mul (continuous_cos.comp p.cont)
theorem contFlux : Continuous p.flux :=
  ((continuous_const.mul continuous_cosh).mul p.contAmp).mul (continuous_sin.comp p.cont)

theorem yDeriv (t : ℝ) (ht : t ∈ Icc (0:ℝ) R) :
    HasDerivAt p.y (p.flux t / cosh t) t := by
  convert (p.ampDeriv t).mul (p.ode t ht).cos using 1
  simp only [rate,speed,flux,sin_two_mul]
  field_simp [(cosh_pos t).ne']
  ring

theorem fluxDeriv (t : ℝ) (ht : t ∈ Icc (0:ℝ) R) :
    HasDerivAt p.flux (-(k^2) * (p.y t * cosh t)) t := by
  convert (((hasDerivAt_cosh t).const_mul (-k)).mul (p.ampDeriv t)).mul (p.ode t ht).sin using 1
  simp only [rate,speed,y,sin_two_mul]
  have h := sin_sq_add_cos_sq (p.f t)
  have htau : sinh t = tau t * cosh t := (div_mul_cancel₀ _ (cosh_pos t).ne').symm
  rw [htau]
  linear_combination -(k * tau t * cosh t * p.amp t * sin (p.f t)) * h

theorem endpoints (h : p.f R = π) : p.flux 0 = 0 ∧ p.flux R = 0 ∧ p.y R ≠ 0 := by
  simp [flux,y,p.start,h,amp,exp_ne_zero]
end Phase

end
end Klein.Sys.Shooting

