import MActual

/-! The quantifier over all labelings and the isometry class of
the marked point are exactly those of the original plan. -/
namespace Klein.CurveComparison
open Primitive Primitive.Lifted Pants.Weave.Paving
noncomputable section
set_option Elab.async false
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}
    {l : ℕ → ℝ} {lam : ℝ} {C : Curves lam l}

def ActualCharts (atlas : Pants.Atlas M K model) (x : X) (C : Curves lam l) : Prop :=
  ∀ g c q, ∀ n : Primitive.Named g c q, ∀ rank, ∀ m : Match C.cycles.surface g c q rank,
    ∃ p : M, atlas.forget p = x ∧ Nonempty (Joint.ActualCut C.frames n m (atlas.C.coord p))

theorem ActualCharts.cuts (h : ActualCharts atlas x C)
    (sys : ∀ k, 3.92932 < l k) (short : ∀ k < 19, l k < 4.19) :
    CutCharts atlas x C := by
  intro g c q n rank m
  obtain ⟨p,hp,⟨z⟩⟩ := h g c q n rank m
  exact ⟨p,hp,⟨z.cut sys short⟩⟩

theorem ActualCharts.normal (h : ActualCharts atlas x C)
    (sys : ∀ k, 3.92932 < l k) (short : ∀ k < 19, l k < 4.19) :
    MarkedNormalForm atlas x C :=
  (h.cuts sys short).normal sys short

#print axioms ActualCharts.normal
end
end Klein.CurveComparison
