import SixteenPath

/-! # Joint continuity along an immersed family of normal paths

The family admits local lifts in a fixed chart near any parameter
pair. In these coordinates the chain rule gives a continuous scalar
derivative, which agrees with the expression computed in the varying
centered frames by uniqueness. -/
namespace Bolza.Tube
open Set Filter Topology
open scoped InnerProductSpace
set_option maxHeartbeats 1300000

variable {X Θ : Type} [TopologicalSpace Θ]

def SmoothFamily (chart : X → ℂ → X) (p : Θ → ℝ → X) : Prop :=
  ∀ u : Θ × Set.Icc (0:ℝ) 1, ∃ z : Θ → ℝ → ℂ,
    z u.1 u.2 = 0 ∧
    ContinuousAt (fun w : Θ × Set.Icc (0:ℝ) 1 => z w.1 w.2) u ∧
    ContinuousAt (fun w : Θ × Set.Icc (0:ℝ) 1 => deriv (z w.1) w.2) u ∧
    ∀ᶠ w : Θ × Set.Icc (0:ℝ) 1 in 𝓝 u,
      DifferentiableAt ℝ (z w.1) w.2 ∧
      ∀ᶠ t : ℝ in 𝓝 (w.2 : ℝ), p w.1 t = chart (p u.1 u.2) (z w.1 t)

theorem SmoothFamily.cont {chart : X → ℂ → X} {p : Θ → ℝ → X} {v : Θ → ℝ → ℂ}
    (a : SmoothFamily chart p) (r : ∀ θ, PathLaw chart (p θ) (v θ))
    {F : X → ℝ} {G : X → ℂ} (h : COne chart F G) :
    Continuous (fun w : Θ × Set.Icc (0:ℝ) 1 => F (p w.1 w.2)) ∧
    Continuous (fun w : Θ × Set.Icc (0:ℝ) 1 => ⟪v w.1 w.2, G (p w.1 w.2)⟫_ℝ) := by
  rw [continuous_iff_continuousAt, continuous_iff_continuousAt, ← forall_and]
  intro u
  obtain ⟨z, hz, hc, hd, he⟩ := a u
  let f : ℂ → ℝ := fun y => F (chart (p u.1 u.2) y)
  let Z : Θ × Set.Icc (0:ℝ) 1 → ℂ := fun w => z w.1 w.2
  have c : ContDiffAt ℝ 1 f (Z u) := by
    rw [show Z u = 0 from hz]
    exact (h (p u.1 u.2)).1
  constructor
  · apply (c.continuousAt.comp hc).congr
    exact he.mono fun w e => congrArg F e.2.self_of_nhds.symm
  · have ce : Continuous (fun b : (ℂ →L[ℝ] ℝ) × ℂ => b.1 b.2) :=
      continuous_fst.clm_apply continuous_snd
    have cf := (c.fderiv_right (m := 0) (by simp)).continuousAt.comp hc
    have e : ContinuousAt
        (fun w : Θ × Set.Icc (0:ℝ) 1 => fderiv ℝ f (z w.1 w.2) (deriv (z w.1) w.2)) u :=
      ce.continuousAt.comp (cf.prodMk hd)
    apply (e.div_const R).congr
    filter_upwards [he,hc.eventually (c.eventually (by simp))] with w hw cw
    have comp := (cw.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt _ hw.1.hasDerivAt
    have eq : (fun t => F (p w.1 t)) =ᶠ[𝓝 (w.2 : ℝ)] f ∘ z w.1 :=
      hw.2.mono fun _ hw' => congrArg F hw'
    have d := (comp.congr_of_eventuallyEq eq).unique (((r w.1).chain h).1 w.2 w.2.property)
    rw [d, mul_div_cancel_left₀ _ (show R ≠ 0 by norm_num [R])]

#print axioms SmoothFamily.cont
end Bolza.Tube
