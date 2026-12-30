import BEnergy

namespace Klein.Sys.Shooting
open Real Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

/-! Center an arbitrary test at the node, then complete the variance square. -/
def W (x : ℝ) := cosh (R*x)
theorem contW : Continuous W := continuous_cosh.comp (continuous_const.mul continuous_id')
theorem mass : 0 ≤ weighted (fun _ => 1) :=
  intervalIntegral.integral_nonneg zero_le_one (fun x _ => by simp [(cosh_pos _).le])

theorem center {f : ℝ → ℝ} (c : Continuous f) (b : ℝ) :
    weighted (fun x => (f x-b)^2) = weighted (fun x => f x^2) -
       2*b*weighted f + b^2*weighted (fun _ => 1) := by
  have h₁ : Continuous (fun x => f x ^ 2 * W x) := (c.pow 2).mul contW
  have h₂ : Continuous (fun x => 2*b*(f x * W x)) := continuous_const.mul (c.mul contW)
  have h₃ : Continuous (fun x => b^2*(1 * W x)) := continuous_const.mul (continuous_const.mul contW)
  unfold weighted
  simp only [← intervalIntegral.integral_const_mul]
  unfold W at h₁ h₂ h₃
  rw [← intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    ← intervalIntegral.integral_add ((h₁.sub h₂).intervalIntegrable _ _) (h₃.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp
  ring

theorem estimate {L : ℝ} (p : Wave L W) (l : 0 ≤ L)
    {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t) (gc : Continuous g) :
    L * (weighted (fun x => f x^2) * weighted (fun _ => 1) - (weighted f)^2) ≤
      weighted (fun x => g x^2) * weighted (fun _ => 1) := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  let b := f p.z
  have v := p.picone contW (fun _ => cosh_pos _) (f:=fun x => f x-b)
    (fun x => (d x).sub_const b) gc (sub_self _)
  have h₁ : Continuous (fun x => g x^2 * W x) := (gc.pow 2).mul contW
  have h₂ : Continuous (fun x => L*((f x-b)^2 * W x)) :=
    continuous_const.mul (((cf.sub continuous_const).pow 2).mul contW)
  simp only [sub_mul,mul_assoc] at v
  rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul] at v
  change 0 ≤ weighted (fun x => g x^2) - L * weighted (fun x => (f x-b)^2) at v
  rw [center cf b] at v
  have u := mul_nonneg l (sq_nonneg (weighted f - b*weighted (fun _ => 1)))
  have m := mul_nonneg v mass
  linarith only [m,u]

#print axioms estimate

end
end Klein.Sys.Shooting

