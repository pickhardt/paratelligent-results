import WChange

/-! # The calculus in transported charts

The scalar and its gradient on the target are both composed with the
inverse marking. The chart functions are then identical, so Green's
identity follows by changing the measure in both integrals. -/
namespace Bolza.Quasi.Surface
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def transported (e : X ≃ₜ Y) (u : Y → ℂ → Y) : X → ℂ → X :=
  fun x z => e.symm (u (e x) z)

variable [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y]
    {σ : Measure X} {τ : Measure Y} {u : Y → ℂ → Y}

theorem Calculus.transported (d : Calculus τ u) (e : X ≃ₜ Y)
    (mp : MeasurePreserving e σ τ) : Calculus σ (Surface.transported e u) := by
  have smooth (f : X → ℝ) (h : C2 (Surface.transported e u) f) : C2 u (f ∘ e.symm) := by
    intro y
    have hz := h (e.symm y)
    change ContDiffAt ℝ 2 (fun z : ℂ => f (e.symm (u (e (e.symm y)) (z/2)))) 0 at hz
    rw [e.apply_symm_apply] at hz
    exact hz
  constructor
  · intro f h
    obtain ⟨hf,hg,hl⟩ := d.intrinsic _ (smooth f h)
    refine ⟨?_,hg.comp e.continuous,hl.comp e.continuous⟩
    simpa only [Function.comp_def,e.symm_apply_apply] using hf.comp e.continuous
  · intro f h a b hab
    have k : Tube.COne (Tube.scaled u) (a ∘ e.symm) (b ∘ e.symm) := by
      intro y
      simpa only [Tube.scaled,Surface.transported,e.apply_symm_apply,Function.comp_apply]
        using hab (e.symm y)
    obtain ⟨hi,hj,eq⟩ := d.green _ (smooth f h) _ _ k
    let F := fun y => (a ∘ e.symm) y * lap u (f ∘ e.symm) y
    let G := fun y => ⟪(b ∘ e.symm) y,grad u (f ∘ e.symm) y⟫_ℝ
    have me : MeasurableEmbedding e := e.toMeasurableEquiv.measurableEmbedding
    have i : Integrable (F ∘ e) σ := (mp.integrable_comp hi.aestronglyMeasurable).mpr hi
    have j : Integrable (G ∘ e) σ := (mp.integrable_comp hj.aestronglyMeasurable).mpr hj
    have r : (∫ x, F (e x) ∂σ) = ∫ x, G (e x) ∂σ :=
      (mp.integral_comp me F).trans (eq.trans (mp.integral_comp me G).symm)
    simp only [F,G,Function.comp_def,e.symm_apply_apply] at i j r
    exact ⟨i,j,r⟩

#print axioms Calculus.transported
end
end Bolza.Quasi.Surface
