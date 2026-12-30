import JGDevelop

/-! # Constructing the primitive sewing and metric development

The reference data are the elementary cycles of the double of four
pairs of pants. The two possible signs correspond to the two gluing
orientations. No matching of a signed intersection matrix, annular
correction, or list of short trace bounds occurs among these inputs. -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000

open Primitive Weave
variable {X E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : X} {model : E → X} {l : ℕ → ℝ} {lam : ℝ} {torus : ℕ → ℕ → ℕ → Prop}

def CutModel (atlas : Atlas M K model) (x : X) (surface : Primitive.Surface l) : Prop :=
  ∀ g c q, Primitive.Named g c q →
    ∃ d : Weave.Double c, ∀ rank, Match surface g c q rank →
      ∀ z : ℤ, Mark.Sign z → ∃ p : M, atlas.forget p = x ∧
        Nonempty (Weave.Cut d surface g q rank (atlas.C.coord p) z)

theorem CutModel.charts {atlas : Atlas M K model} {x : X}
    {u : Primitive.Geometry lam l torus} (h : CutModel atlas x u.surface) :
    u.Charts (atlas.Words x l) := by
  intro g c q rank n m
  obtain ⟨d,k⟩ := h g c q n
  refine ⟨d.reference n (layoutFacts m.layout).2.1,?_⟩
  intro _ z _ sign _
  obtain ⟨p,hp,⟨b⟩⟩ := k rank m z sign
  exact ⟨b.shift,⟨b.sewing n m⟩,p,hp,⟨b.development n m atlas.regular⟩⟩

#print axioms CutModel.charts
end
end Klein.Pants
