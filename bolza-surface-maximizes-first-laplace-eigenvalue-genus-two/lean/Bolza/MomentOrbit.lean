import MomentCovarianceBase
import MomentSym
import MomentTransfer

/-! # All 96 copies from the three generator laws

The orthonormal frame at the image may differ by any rotation or
reflection. Changing it leaves the five contractions unchanged. -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Lens Quasi.Mirrors
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000

theorem State.Same.trans {s t u : State} (h : s.Same t) (k : t.Same u) : s.Same u :=
  ⟨h.1.trans k.1,h.2.1.trans k.2.1,h.2.2.1.trans k.2.2.1,
    h.2.2.2.1.trans k.2.2.2.1,h.2.2.2.2.trans k.2.2.2.2⟩

theorem Covariant.word {X : Type} [MeasurableSpace X] {μ : Measure X}
    {a : Frame μ} {f : X → State} (h : Covariant a f) (w : List (Fin 3)) :
    ∀ᵐ z ∂μ, (f (a.act w z)).Same (f z) := by
  induction w with
  | nil => exact Filter.Eventually.of_forall fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons i w ih =>
    filter_upwards [(a.preserves w).quasiMeasurePreserving.ae (h i),ih] with z e d
    exact e.same.trans ((State.act_same i _).trans d)

attribute [local instance] Model.meas Model.finite

theorem Covariant.onTiles {m : Model} {a : TriangleCover m Triangle.P Triangle.Q}
    {g : Frame m.μ} {f : m.X → State} {r : TrialIntegrals}
    (h : Covariant g f) (words : Words a.tiles g)
    (base : ∀ᵐ x ∂line, ∀ᵐ y ∂line, Framed (f (a.tiles.atPoint 0 x y)) (reference r x y)) :
    OnTiles a r f := by
  obtain ⟨w,e⟩ := words
  have hv := a.ae 0 (ae_all_iff.mpr fun k => h.word (w k))
  filter_upwards [e,hv,base] with x f₁ f₂ f₃
  filter_upwards [f₁,f₂,f₃] with y eq hy hb
  intro k
  rw [eq k]
  exact (hy k).trans hb.same

#print axioms Covariant.word
#print axioms Covariant.onTiles
end
end Bolza.Moment
