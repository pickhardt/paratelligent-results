import DiskMetric

/-! A rotation intertwining centered covers preserves the norm of a
velocity at zero. In the regular affine coordinate this gives the
transformation rule for the metric density under a covered map. -/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Metric Filter Topology
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {ρ : Point → ℝ} (m : HyperbolicData ρ)

theorem velocity_at {p : Point} (hp : P (abscissa p) ≠ 0) :
    HasDerivAt (fun z => abscissa (m.cover p z)) (m.velocity p 0) 0 := by
  rcases m.charts p 0 (by simp) with ⟨x,y,hx,_,he⟩|⟨u,w,_,_,hu,he⟩
  · have hc : (fun z => abscissa (m.cover p z)) =ᶠ[𝓝 0] x := by
      filter_upwards [he] with z e
      rw [e.2.1,basePoint_aff (x z,y z) e.1]
      rfl
    have hz : x 0 = abscissa p := by simpa only [m.center] using hc.self_of_nhds.symm
    have hy : y 0 ≠ 0 := by
      intro h
      apply hp
      rw [← hz, ← he.self_of_nhds.1,h]
      norm_num
    rw [he.self_of_nhds.2.2,if_neg hy]
    exact hx.differentiableAt.hasDerivAt.congr_of_eventuallyEq hc
  · have h := he.self_of_nhds.2.1
    rw [m.center] at h
    simp [h,Quintic.inf,hu,basePoint_none,abscissa,P] at hp

private theorem covers_at {g : Point ≃ Point} {f : ℂ → ℂ} (hf : Covers g f)
    {p : Point} (hp : P (abscissa p) ≠ 0) :
    DifferentiableAt ℂ f (abscissa p) ∧
      f (abscissa p) = abscissa (g p) ∧ P (abscissa (g p)) ≠ 0 := by
  cases p with
  | none => simp [abscissa,P] at hp
  | some p =>
    obtain ⟨hd,q,hq,he,hr⟩ := hf p hp
    rw [hq]
    exact ⟨hd,he.symm,hr⟩

theorem velocity_norm (g : Point ≃ Point) (hg : Biholomorphic g)
    (f : ℂ → ℂ) (hf : Covers g f) {p : Point} (hp : P (abscissa p) ≠ 0) :
    ‖deriv f (abscissa p)‖ * ‖m.velocity p 0‖ = ‖m.velocity (g p) 0‖ := by
  obtain ⟨a,ha,he⟩ := m.rotations g hg p
  obtain ⟨hd,_,hq⟩ := covers_at hf hp
  have h₁ := m.velocity_at hp
  have h₂ := m.velocity_at hq
  have hc : ContinuousAt (fun z => P (abscissa (m.cover p z))) 0 :=
    (h₁.continuousAt.pow 5).sub h₁.continuousAt
  have hr : P (abscissa (m.cover p 0)) ≠ 0 := by rw [m.center]; exact hp
  have eq : (f ∘ (fun z => abscissa (m.cover p z))) =ᶠ[𝓝 0]
      (fun z => abscissa (m.cover (g p) z)) ∘ (fun z => a * z) := by
    filter_upwards [hc.eventually_ne hr,isOpen_ball.mem_nhds
      (by simp : (0:ℂ) ∈ ball (0:ℂ) 1)] with z e b
    simp only [Function.comp_apply,(covers_at hf e).2.1,he z b]
  have hd' : HasDerivAt f (deriv f (abscissa p)) (abscissa (m.cover p 0)) := by
    rw [m.center]; exact hd.hasDerivAt
  have h₂' : HasDerivAt (fun z => abscissa (m.cover (g p) z)) (m.velocity (g p) 0)
      (a * 0) := by rw [mul_zero]; exact h₂
  have hr' : HasDerivAt (fun z : ℂ => a * z) a 0 := by
    simpa using (hasDerivAt_id' (0:ℂ)).const_mul a
  have id := (hd'.comp 0 h₁).unique ((h₂'.comp 0 hr').congr_of_eventuallyEq eq)
  simpa only [norm_mul,ha,mul_one] using congrArg norm id

private theorem central_speed (p : Point) : ρ p * ‖m.velocity p 0‖ ^ 2 = 4 := by
  have e := m.isometry p 0 (by simp)
  rw [m.center] at e
  have h := congrArg (fun t : ℝ => t^2) e
  simpa [mul_pow,Real.sq_sqrt (m.positive p).le,show (2:ℝ)^2 = 4 by norm_num] using h

include m in
theorem length (g : Point ≃ Point) (hg : Biholomorphic g)
    (f : ℂ → ℂ) (hf : Covers g f) :
    ∀ᵐ x ∂SheetArea.measure ρ, ρ x = ‖deriv f (abscissa x)‖^2 * ρ (g x) := by
  letI := SheetArea.nonatomic ρ
  filter_upwards [regular_full (SheetArea.measure ρ) (Equiv.refl Point)] with p hp
  change P (abscissa p) ≠ 0 at hp
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr (m.regular p))
  apply mul_right_cancel₀ hn
  rw [m.central_speed p,mul_comm _ (ρ (g p)),mul_assoc,← mul_pow,
    m.velocity_norm g hg f hf hp,m.central_speed (g p)]

#print axioms velocity_at
#print axioms velocity_norm
#print axioms length
end
end Bolza.Geo.HyperbolicData
