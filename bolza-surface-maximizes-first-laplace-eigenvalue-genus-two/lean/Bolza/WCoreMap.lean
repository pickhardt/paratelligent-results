import WStokesForms
import ProjLawJet
import WActionJet

/-! # Isometries intertwine recentering maps locally

Use only a local inverse at the new center. The common tangent
identity follows by differentiating the equality of germs along 1. -/
namespace Bolza.Poincare.Center
open Tube Metric Filter Topology MeasureTheory Quasi Quasi.Surface
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

variable {X : Type} [MeasurableSpace X] {p : X → ℂ → X} {μ : Measure X}
    {a : Mirrors.Frame μ} (b : MirrorGerm p a)

theorem unscaled (i : Fin 3) (x : X) :
    ∀ᶠ z in 𝓝 (0:ℂ), a.g i (p x z) = p (a.g i x) (b.A i x z) := by
  have t : Tendsto (fun z : ℂ => 2 * z) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_id (x := (0:ℂ))).const_mul (2:ℂ)
  filter_upwards [t.eventually (b.germ i x)] with z e
  have d : b.A i x (2*z) = 2 * b.A i x z := by
    simpa only [Complex.real_smul,Complex.ofReal_ofNat] using (b.A i x).map_smul (2:ℝ) z
  simpa only [scaled,d,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)] using e

variable [TopologicalSpace X] (c : Tube.Centered p)

theorem tangent_map (i : Fin 3) (x : X) :
    ∀ᶠ z in 𝓝 (0:ℂ), (transition c (a.g i x) (b.A i x z) ∘ (b.A i x))
      =ᶠ[𝓝 z] (b.A i (p x z)) ∘ transition c x z := by
  let A := b.A i x
  have he := unscaled b i x
  filter_upwards [he,he.eventually_nhds,ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)]
    with z eq ez hz
  have haz : A z ∈ ball (0:ℂ) 1 := by simpa only [mem_ball,dist_zero_right,A.norm_map] using hz
  let y := p x z
  let u := transition c x z
  let v := transition c (a.g i x) (A z)
  have tu : Tendsto u (𝓝 z) (𝓝 0) := by
    have t : ContinuousAt u z := (shift_diff hz _).continuousAt
    simpa only [u,transition,shift_zero] using t.tendsto
  have tv : Tendsto v (𝓝 (A z)) (𝓝 0) := by
    have t : ContinuousAt v (A z) := (shift_diff haz _).continuousAt
    simpa only [v,transition,shift_zero] using t.tendsto
  have ta : Tendsto A (𝓝 z) (𝓝 (A z)) := A.continuous.tendsto _
  have tb : Tendsto (b.A i y) (𝓝 0) (𝓝 0) := by
    simpa using (b.A i y).continuous.tendsto 0
  obtain ⟨e,h₀,k⟩ := c.op (a.g i y)
  have inj : Set.InjOn (p (a.g i y)) e.source := k ▸ e.injOn
  have n := e.open_source.mem_nhds h₀
  filter_upwards [ez,tu.eventually (unscaled b i y),(tv.comp ta).eventually n,
    (tb.comp tu).eventually n,isOpen_ball.mem_nhds hz,ta.eventually (isOpen_ball.mem_nhds haz)]
    with w ew ey m l hw haw
  refine inj m l ?_
  change p (a.g i (p x z)) (v (A w)) = p (a.g i y) (b.A i y (u w))
  rw [← ey]
  change _ = a.g i (p (p x z) (transition c x z w))
  rw [eq,change c x hz hw,ew]
  exact change c (a.g i x) haz haw

private theorem dir_complex {g : ℂ → ℂ} {z : ℂ}
    (h : DifferentiableAt ℂ g z) (v : ℂ) : fderiv ℝ g z v = deriv g z * v := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℂ g z v = _
  rw [deriv,mul_comm,← smul_eq_mul,← map_smul,smul_eq_mul,mul_one]

theorem tangent_deriv {u v : ℂ → ℂ} {A B : ℂ ≃ₗᵢ[ℝ] ℂ} {w : ℂ}
    (hu : DifferentiableAt ℂ u w) (hv : DifferentiableAt ℂ v (A w))
    (e : v ∘ A =ᶠ[𝓝 w] B ∘ u) : deriv v (A w) * A 1 = B (deriv u w) := by
  have k := congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) (e.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_comp w (hv.restrictScalars ℝ) A.differentiableAt,
      fderiv_comp w B.differentiableAt (hu.restrictScalars ℝ),
      A.hasFDerivAt.fderiv,B.hasFDerivAt.fderiv] at k
  change fderiv ℝ v (A w) (A 1) = B (fderiv ℝ u w 1) at k
  rwa [dir_complex hv,dir_complex hu,mul_one] at k

#print axioms tangent_map
#print axioms tangent_deriv
end
end Bolza.Poincare.Center
