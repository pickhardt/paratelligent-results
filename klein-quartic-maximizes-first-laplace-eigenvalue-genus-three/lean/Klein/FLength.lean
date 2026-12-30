import FSIntrinsic
import FLocate

/-! # Realizing the local comparison by a length metric -/
namespace Klein.Hexagonal.Comparison
open Stability MetricComparison CellComparison KleinMap
open QuadraticComparison (Data)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 440000
set_option maxRecDepth 56000
variable {E Y K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace Y] [MetricSpace K]
attribute [local instance] CircuitComparison.Reference.normed CircuitComparison.Reference.inner
  SpectralSurface.Base.normed SpectralSurface.Base.inner
open Stability.Tiles.Triangulation.Standard Stability.Tiles.Triangulation
open ComplexTest Hurwitz DeckFrame
open Symmetry.Canonical ComplexColumn Symmetry.Projective

def Realization (a : Data E (objective basepoint)) (h : E) (p : Marking)
    (r : ‖h‖ ≤ 0.065) : Prop :=
  ∃ (c : Solution a h) (e : KleinCurve ≃ₜ Glued p),
    ∀ x, Stretch.Intrinsic (Stretch.adapt a.scalar c.w (small a h r) e x)

theorem Realization.matched {a : Data E (objective basepoint)} {h : E} {p : Marking}
    {r : ‖h‖ ≤ 0.065} (d : Realization a h p r) :
    Stretch.Matched a h p r := by
  obtain ⟨c,e,b⟩ := d
  exact ⟨c,e,fun x => (b x).tangent⟩

def ofLength (P : Chart E) (a : Data E (objective basepoint))
    (realize : ∀ h, 0 < ‖h‖ → ∀ r : ‖h‖ ≤ 0.065, G ≤ first (Glued (P.P h)) →
        Realization a h (P.P h) r) : Family E :=
  ⟨P,a,fun h l r q => (realize h l r q).matched⟩

#print axioms ofLength
end
end Klein.Hexagonal.Comparison
