import MGDrawing
import LGCuts
/-! # Recovery of oriented cuts from local drawing data -/
namespace Klein.Pants
open Primitive Weave
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 30000
variable {X E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : X} {model : E → X} {l : ℕ → ℝ}

structure GeometricCuts (atlas : Atlas M K model) (x : X) (cycles : Lifted.Cycles l) : Prop where
  mirror : MirrorLaw atlas
  draw : ∀ g c q, Primitive.Named g c q → ∀ rank, Match cycles.surface g c q rank →
    ∃ p : M, atlas.forget p = x ∧ Nonempty (Weave.Paving.Drawing cycles g c q rank (atlas.C.coord p))

theorem GeometricCuts.oriented {atlas : Atlas M K model} {x : X} {cycles : Lifted.Cycles l}
    (h : GeometricCuts atlas x cycles) (sys : ∀ i, 3.92932 < l i)
    (short : ∀ i < 19, l i < 4.19) : OrientedCuts atlas x cycles.surface := by
  refine ⟨h.mirror,?_⟩
  intro g c q n rank m
  obtain ⟨p,hp,⟨v⟩⟩ := h.draw g c q n rank m
  exact ⟨p,hp,⟨v.marked n m sys short⟩⟩

#print axioms GeometricCuts.oriented
end
end Klein.Pants
