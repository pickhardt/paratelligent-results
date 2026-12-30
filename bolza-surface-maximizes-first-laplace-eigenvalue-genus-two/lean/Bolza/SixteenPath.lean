import SixteenSheets

/-! # Differentiation on the normal paths of a cylinder

Each lift is centered at the point of differentiation. The speed in
the normalized parameter is R times the unit tangent. At the endpoints
we retain the ordinary derivative of the germ and compare it with the
one-sided derivative to obtain continuity on the closed interval. -/
namespace Bolza.Tube
open Set Filter Topology
open scoped InnerProductSpace

def PathLaw {X : Type} (chart : X → ℂ → X) (p : ℝ → X) (v : ℝ → ℂ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ z : ℝ → ℂ,
    z t = 0 ∧ ContDiffAt ℝ 1 z t ∧ HasDerivAt z (R • v t) t ∧
    ∀ᶠ s in 𝓝 t, p s = chart (p t) (z s)

theorem PathLaw.chain {X : Type} {chart : X → ℂ → X} {p : ℝ → X} {v : ℝ → ℂ}
    (a : PathLaw chart p v) {F : X → ℝ} {G : X → ℂ} (h : COne chart F G) :
    (∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt (fun x => F (p x)) (R * ⟪v t, G (p t)⟫_ℝ) t) ∧
      ContinuousOn (fun t => R * ⟪v t, G (p t)⟫_ℝ) (Set.Icc 0 1) := by
  have step (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x => F (p x)) (R * ⟪v t, G (p t)⟫_ℝ) t ∧
      ContDiffAt ℝ 1 (fun x => F (p x)) t := by
    obtain ⟨z, hz, hc, hd, he⟩ := a t ht
    have eq : (fun x => F (p x)) =ᶠ[𝓝 t] (fun w => F (chart (p t) w)) ∘ z :=
      he.mono fun _ e => congrArg F e
    obtain ⟨c, d⟩ := h (p t)
    rw [← hz] at c d
    refine ⟨?_, (c.comp t hc).congr_of_eventuallyEq eq⟩
    have e := d.comp_hasDerivAt t hd
    rw [innerSL_apply, real_inner_smul_right, real_inner_comm] at e
    exact e.congr_of_eventuallyEq eq
  refine ⟨fun t ht => (step t ht).1, ?_⟩
  have c : ContDiffOn ℝ 1 (fun x => F (p x)) (Icc 0 1) :=
    fun t ht => (step t ht).2.contDiffWithinAt
  have u := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)
  apply (c.continuousOn_derivWithin u le_rfl).congr
  exact fun t ht => ((step t ht).1.hasDerivWithinAt.derivWithin (u t ht)).symm

#print axioms PathLaw.chain
end Bolza.Tube
