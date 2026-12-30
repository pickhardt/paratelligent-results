import FourteenDegreeBase

/-! Normalize the target coordinates by the inverse tangent map.
In these coordinates the derivative at the harmonic center is the
identity, so the resulting index does not depend on a sign convention. -/
namespace Klein.HarmonicBall
open Metric Set
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {H M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : H → M} {radius : H → ℝ} {origin : H} {path : ℝ → M}
    {coord : M → Fin 12 → ℝ} (a : HarmonicBall f radius origin path coord E)

def normalized : E → E := a.J.symm ∘ a.F

def target : M → E := a.J.symm ∘ coord

theorem derivative : HasFDerivAt a.normalized (ContinuousLinearMap.id ℝ E) 0 := by
  have d := (a.J.symm : (Fin 12 → ℝ) →L[ℝ] E).hasFDerivAt.comp 0 a.regular
  have e : (a.J.symm : (Fin 12 → ℝ) →L[ℝ] E).comp
      (a.J : E →L[ℝ] (Fin 12 → ℝ)) = ContinuousLinearMap.id ℝ E := by
    ext x
    exact a.J.symm_apply_apply x
  rw [e] at d
  exact d

theorem continuous : ContinuousOn a.normalized (closure (ball (0 : E) 0.14)) :=
  (a.J.symm.continuous.comp_continuousOn a.cont).mono closure_ball_subset_closedBall

theorem segment : ContinuousOn (a.target ∘ path) (Icc (0 : ℝ) 1) := by
  have c : Continuous (fun t : ℝ => (1 - t) • coord (path 0) + t • coord (path 1)) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  exact (a.J.symm.continuous.comp c).continuousOn.congr
    (fun t ht => congrArg a.J.symm (a.straight t ht))

theorem identity_at (h : H) : a.normalized (a.encode h).val = a.target (f h) :=
  congrArg a.J.symm (a.agrees h)

theorem at_zero : a.normalized 0 = a.target (f origin) := by
  rw [← a.center,a.identity_at]

theorem decode {z : E} (hz : z ∈ closure (ball (0 : E) 0.14)) {p : M}
    (e : a.normalized z = a.target p) :
    ∃ h, (a.encode h).val = z ∧ f h = p := by
  let x : closedBall (0 : E) 0.14 := ⟨z,closure_ball_subset_closedBall hz⟩
  let h := a.encode.symm x
  have u : (a.encode h).val = z := congrArg Subtype.val (a.encode.apply_symm_apply x)
  refine ⟨h,u,a.marked (a.J.symm.injective ?_)⟩
  change a.target (f h) = a.target p
  rw [← a.identity_at,u,e]

theorem avoids (b : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ h, radius h = 0.14 → f h ≠ path s) :
    ∀ t ∈ Icc (0 : ℝ) 1, (a.target ∘ path) t ∉
      a.normalized '' frontier (ball (0 : E) 0.14) := by
  rintro t ht ⟨z,hz,e⟩
  obtain ⟨h,hz',he⟩ := a.decode hz.1 (p := path t) e
  have hs : ‖z‖ = 0.14 := by
    simpa only [mem_sphere, dist_zero_right] using frontier_ball_subset_sphere hz
  exact b t ht.1 ht.2 h (by rw [← a.norm_eq,hz',hs]) he

#print axioms derivative
#print axioms segment
#print axioms decode
#print axioms avoids
end
end Klein.HarmonicBall
