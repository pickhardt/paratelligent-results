import NineteenSurface

/-! # Orthogonal changes of centered disk coordinates

The trace of a bilinear form is unchanged by a real orthogonal
change of frame, including an orientation-reversing one.  Only the
germ of a change of chart enters this argument. -/
namespace Bolza.Quasi.Surface
open Filter Topology Lens
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private theorem frame (A : ℂ ≃ₗᵢ[ℝ] ℂ) (z : ℂ) :
    ⟪A 1,z⟫_ℝ • A 1 + ⟪A Complex.I,z⟫_ℝ • A Complex.I = z := by
  rw [A.inner_map_eq_flip,A.inner_map_eq_flip,← map_smul,← map_smul,← map_add]
  have e (u : ℂ) : ⟪(1:ℂ),u⟫_ℝ • (1:ℂ) + ⟪Complex.I,u⟫_ℝ • Complex.I = u := by
    simp [Complex.inner,Complex.mul_re,Complex.real_smul,Complex.re_add_im]
  rw [e,A.apply_symm_apply]

private theorem trace_form (A : ℂ ≃ₗᵢ[ℝ] ℂ) (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    B (A 1) (A 1) + B (A Complex.I) (A Complex.I) =
    B 1 1 + B Complex.I Complex.I := by
  have expand (z : ℂ) :
      B z z = ⟪z,1⟫_ℝ * B 1 z + ⟪z,Complex.I⟫_ℝ * B Complex.I z := by
    have e : ⟪z,1⟫_ℝ • (1:ℂ) + ⟪z,Complex.I⟫_ℝ • Complex.I = z := by
      rw [real_inner_comm (1:ℂ) z,real_inner_comm Complex.I z]
      exact frame (LinearIsometryEquiv.refl ℝ ℂ) z
    conv_lhs => arg 1; rw [← e]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [expand,expand (A Complex.I)]
  have pair (u : ℂ) :
      ⟪A 1,u⟫_ℝ * B u (A 1) + ⟪A Complex.I,u⟫_ℝ * B u (A Complex.I) = B u u := by
    simpa only [map_add,map_smul,smul_eq_mul] using congrArg (B u) (frame A u)
  rw [← pair 1,← pair Complex.I]
  ring

private theorem twice {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (v : ℂ) :
    dir v (dir v f) 0 = fderiv ℝ (fderiv ℝ f) 0 v v := by
  have d : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hf.fderiv_right (by norm_num)
  change fderiv ℝ (fun z => fderiv ℝ f z v) 0 v = _
  rw [fderiv_clm_apply (d.differentiableAt le_rfl) (differentiableAt_const v)]
  simp

private theorem pull_dir (A : ℂ →L[ℝ] ℂ) {f : ℂ → ℝ} {z : ℂ}
    (df : DifferentiableAt ℝ f (A z)) (v : ℂ) :
    dir v (f ∘ A) z = dir (A v) f (A z) := by
  rw [dir,(df.hasFDerivAt.comp z A.hasFDerivAt).fderiv]
  rfl

private theorem pull_twice (A : ℂ →L[ℝ] ℂ) {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (v : ℂ) :
    dir v (dir v (f ∘ A)) 0 = fderiv ℝ (fderiv ℝ f) 0 (A v) (A v) := by
  have h : ContDiffAt ℝ 2 f (A 0) := by rw [map_zero]; exact hf
  have e : dir v (f ∘ A) =ᶠ[𝓝 0] (dir (A v) f ∘ A) := by
    filter_upwards [A.continuous.continuousAt.eventually (h.eventually (by norm_num))] with z hz
    exact pull_dir A (hz.differentiableAt (by norm_num)) v
  rw [(dir_congr v e).eq_of_nhds,pull_dir A (dir_diff _ h),map_zero,twice hf]

theorem lap_frame (A : ℂ ≃ₗᵢ[ℝ] ℂ) {f : ℂ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    ContDiffAt ℝ 2 (f ∘ A) 0 ∧ (chartJet (f ∘ A)).l = (chartJet f).l := by
  let L : ℂ →L[ℝ] ℂ := A.toContinuousLinearEquiv.toContinuousLinearMap
  have h : ContDiffAt ℝ 2 f (L 0) := by rw [map_zero]; exact hf
  refine ⟨h.comp 0 L.contDiff.contDiffAt,?_⟩
  change (chartJet (f ∘ L)).l = _
  simp only [chartJet,pull_twice L hf,twice hf]
  exact congrArg Neg.neg (trace_form A (fderiv ℝ (fderiv ℝ f) 0))

theorem orthogonal_pull {X : Type} {p : X → ℂ → X} (g : X → X)
    (h : ∀ x, ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, (fun z => g (Tube.scaled p x z)) =ᶠ[𝓝 0]
      fun z => Tube.scaled p (g x) (A z))
    (f : X → ℝ) (hf : C2 p f) :
    C2 p (f ∘ g) ∧ ∀ x, lap p (f ∘ g) x = lap p f (g x) := by
  have k (x : X) : ContDiffAt ℝ 2 (chart p (f ∘ g) x) 0 ∧
      lap p (f ∘ g) x = lap p f (g x) := by
    obtain ⟨A,e⟩ := h x
    have m : chart p (f ∘ g) x =ᶠ[𝓝 0] (chart p f (g x) ∘ A) := by
      filter_upwards [e] with z hz
      exact congrArg f hz
    obtain ⟨a,b⟩ := lap_frame A (hf (g x))
    exact ⟨a.congr_of_eventuallyEq m, (congrArg Jet.l (chartJet_congr m)).trans b⟩
  exact ⟨fun x => (k x).1,fun x => (k x).2⟩

#print axioms orthogonal_pull
end
end Bolza.Quasi.Surface

