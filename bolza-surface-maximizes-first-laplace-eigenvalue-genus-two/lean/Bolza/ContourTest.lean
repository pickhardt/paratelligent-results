import ContourUnique
import ContourPeriods

/-! The matching condition uses only the actual integrals of holomorphic
forms over the image loops. Both columns are tested against every choice
of local primitives. Existence of the primitives is included. -/
namespace Bolza.Geo
open MeasureTheory PC Natural
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 8000

def imageIntegral {q : Quintic} {g : ℂ → ℂ} (A : Potentials q g)
    (f : Quintic.base.Curve ≃ₜ q.Curve) (i : Fin 4) :=
  ∫ t in Set.Ioc (0:ℝ) 1, deriv (A.F (along f (circles i) t) ∘ along f (circles i)) t

def SamePeriods (a : Parameters) (q : Quintic) (f : Quintic.base.Curve ≃ₜ q.Curve) : Prop :=
  ∀ j : Fin 2, ∃ g : ℂ → ℂ, q.FirstKind g ∧ Nonempty (Potentials q g) ∧
    ∀ A : Potentials q g, ∀ i, imageIntegral A f i = contour a j i

theorem Separate.same {s : Separate} (t : Primitives s.hom s.paths) (a : Parameters)
    {q : Quintic} {f : Quintic.base.Curve ≃ₜ q.Curve} (sm : SmoothMap q f) :
    SamePeriods a q f ↔ s.matches a q f := by
  have read (g : ℂ → ℂ) (hg : q.FirstKind g) :
      ∃ A : Potentials q g, ∀ i, imageIntegral A f i =
        ∑ k, (s.hom.read q (f ∘ Quintic.base.loop (circles i).x (circles i).y) k : ℂ) *
          (s.paths q).period g k := by
    obtain ⟨A,w⟩ := t q g hg
    refine ⟨A,fun i => ?_⟩
    rw [imageIntegral,w _ (along_arc f sm (circles i)) (along_closed _ _),along_loop]
  constructor
  · intro h j
    obtain ⟨g,hg,_,e⟩ := h j
    obtain ⟨A,w⟩ := read g hg
    exact ⟨g,hg,fun i => (w i).symm.trans (e A i)⟩
  · intro h j
    obtain ⟨g,hg,e⟩ := h j
    obtain ⟨A,w⟩ := read g hg
    exact ⟨g,hg,⟨A⟩,fun B i => (B.along_unique A f sm (circles i)).trans ((w i).trans (e i))⟩

#print axioms Separate.same
end
end Bolza.Geo
