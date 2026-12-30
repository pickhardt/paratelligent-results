import IChartUnivalent
import KFlux
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # A univalent solution in an isothermal coordinate

Composing a solution with the inverse of any regular local solution
annihilates its antiholomorphic derivative. The resulting univalent
holomorphic germ has a holomorphic inverse, which gives a differentiable
right inverse to the original map. -/
namespace Bolza.Quasi.Surface.Curv
open Complex Filter Topology Poincare
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 17000

variable {F H Φ b : ℂ → ℂ} {S : Set ℂ}

private theorem undo_chart (z : Φ 0 = 0)
    (h : ContDiffAt ℝ 2 Φ 0) (inj : Function.Injective (fderiv ℝ Φ 0)) :
    ∃ H : ℂ → ℂ, H 0 = 0 ∧ ContDiffAt ℝ 2 H 0 ∧ Φ ∘ H =ᶠ[𝓝 0] id := by
  let L := (fderiv ℝ Φ 0).toLinearMap
  have i : Function.Injective L := inj
  let e : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective L ⟨i, LinearMap.surjective_of_injective i⟩).toContinuousLinearEquiv
  have df : HasFDerivAt Φ (e : ℂ →L[ℝ] ℂ) 0 :=
    (h.differentiableAt (by norm_num)).hasFDerivAt
  have hn : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  refine ⟨h.localInverse df hn,?_,?_,?_⟩
  · simpa only [z] using h.localInverse_apply_image df hn
  · simpa only [z] using h.to_localInverse df hn
  · have k := (h.hasStrictFDerivAt' df hn).eventually_right_inverse
    rw [z] at k
    exact k

private theorem complex_of_bar {g : ℂ → ℂ} {z : ℂ}
    (dg : DifferentiableAt ℝ g z) (h : D I g z = 0) : DifferentiableAt ℂ g z := by
  rw [differentiableAt_iff_restrictScalars ℝ dg]
  refine ⟨D (-I) g z • ContinuousLinearMap.id ℂ ℂ,?_⟩
  ext1 t
  rw [split_fderiv g z t,h,zero_mul,add_zero]
  rfl

private theorem factor_analytic (hF : ContDiffAt ℝ 3 F 0)
    (h : D I F =ᶠ[𝓝 0] fun z => D (-I) F z * b z)
    (hp : ContDiffAt ℝ 2 Φ 0) (ph : D I Φ =ᶠ[𝓝 0] fun z => D (-I) Φ z * b z)
    (h₀ : H 0 = 0) (hh : ContDiffAt ℝ 2 H 0) (inv : Φ ∘ H =ᶠ[𝓝 0] id) :
    AnalyticAt ℂ (F ∘ H) 0 := by
  have t : Tendsto H (𝓝 0) (𝓝 0) := by simpa only [h₀] using hh.continuousAt.tendsto
  have an : ∀ᶠ w in 𝓝 (0:ℂ), DifferentiableAt ℂ (F ∘ H) w := by
    filter_upwards [t.eventually (hF.eventually (by norm_num)),t.eventually h,
      t.eventually (hp.eventually (by norm_num)),t.eventually ph,
      hh.eventually (by norm_num),inv.eventually_nhds] with w a k u v r s
    have df := a.differentiableAt (by norm_num)
    have dh := r.differentiableAt (by norm_num)
    have q := inverse_bel (u.differentiableAt (by norm_num)) dh s v
    apply complex_of_bar (df.comp _ dh)
    change D I F (H w) = D (-I) F (H w) * b (H w) at k
    rw [chain_bar_z df dh,k,mul_assoc,← mul_add,q,mul_zero]
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (an.filter_mono nhdsWithin_le_nhds) an.self_of_nhds.continuousAt

private theorem regular_of_right {G : ℂ → ℂ} {a : ℂ}
    (df : DifferentiableAt ℝ F 0) (g₀ : G a = 0)
    (dg : DifferentiableAt ℝ G a) (inv : F ∘ G =ᶠ[𝓝 a] id) :
    Function.Injective (fderiv ℝ F 0) := by
  have d : DifferentiableAt ℝ F (G a) := by rwa [g₀]
  have k := inv.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp a d dg,g₀,fderiv_id] at k
  apply (LinearMap.injective_iff_surjective (f:=(fderiv ℝ F 0).toLinearMap)).mpr
  intro t
  exact ⟨fderiv ℝ G a t,congrArg (fun L : ℂ →L[ℝ] ℂ => L t) k⟩

theorem injective_of_factor (hF : ContDiffAt ℝ 3 F 0)
    (hS : S ∈ 𝓝 (0:ℂ)) (inj : Set.InjOn F S)
    (h : D I F =ᶠ[𝓝 0] fun z => D (-I) F z * b z)
    (coord : ∃ Φ : ℂ → ℂ, Φ 0 = 0 ∧ ContDiffAt ℝ 2 Φ 0 ∧
      Function.Injective (fderiv ℝ Φ 0) ∧ D I Φ =ᶠ[𝓝 0] fun z => D (-I) Φ z * b z) :
    Function.Injective (fderiv ℝ F 0) := by
  obtain ⟨φ,φ₀,hφ,iφ,eφ⟩ := coord
  obtain ⟨H,h₀,hh,inv⟩ := undo_chart φ₀ hφ iφ
  have an := factor_analytic hF h hφ eφ h₀ hh inv
  let T := {w : ℂ | H w ∈ S ∧ φ (H w) = w}
  have t : Tendsto H (𝓝 0) (𝓝 0) := by simpa only [h₀] using hh.continuousAt.tendsto
  have m : T ∈ 𝓝 (0:ℂ) := inter_mem (t hS) inv
  have j : Set.InjOn (F ∘ H) T := by
    rintro x ⟨hx,e⟩ y ⟨hy,d⟩ k
    rw [← e,← d,inj hx hy k]
  obtain ⟨W,w,o,_,r⟩ := Crossing.Parameter.inverse an m j
  have d : DifferentiableAt ℝ H (W ((F ∘ H) 0)) := by
    rw [o]
    exact hh.differentiableAt (by norm_num)
  apply regular_of_right (G:=H ∘ W) (a:=(F ∘ H) 0) (hF.differentiableAt (by norm_num))
  · rw [Function.comp_apply,o,h₀]
  · exact d.comp _ (w.differentiableAt.restrictScalars ℝ)
  · exact r

#print axioms injective_of_factor
end
end Bolza.Quasi.Surface.Curv
