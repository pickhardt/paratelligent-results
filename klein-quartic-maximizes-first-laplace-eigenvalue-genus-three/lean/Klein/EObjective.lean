import EIdentify
import CMModuli

/-! # Consequences for the moduli point and its variational invariant -/
namespace Klein.Hexagonal.KleinMap
open Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {p : Marking} {Y : Type} [MetricSpace Y]

theorem forget_rigid (h : FootData p) {L : ℝ}
    (s : SystolicBound (Glued p) L) (hs : 3.91 < L) :
    forget p = basepoint :=
  (isometric p reference).mpr (rigid_marking h s hs)

theorem tiled_objective (g : Segments Y) (t : Tiling p Y) (h : FootData p)
    (s : SystolicBound Y (8 * invCosh (1/2 + cos (2*π/7)))) :
    first Y = objective basepoint := by
  obtain ⟨e⟩ := identify_tiled g t h s
  exact first_eq e

/-- The geometric input for the named surface. Its gluing signs, integral
turns, isometry class and variational invariant are not part of the data. -/
structure KleinPresentation (Y : Type) [MetricSpace Y] : Prop where
  segments : Segments Y
  cut : ∃ q : Marking, FootData q ∧ Nonempty (Tiling q Y)
  systole : SystolicBound Y (8 * invCosh (1/2 + cos (2*π/7)))

theorem KleinPresentation.isometry (h : KleinPresentation Y) :
    Nonempty (Y ≃ᵢ Glued reference) := by
  obtain ⟨q,hq,⟨t⟩⟩ := h.cut
  exact identify_tiled h.segments t hq h.systole

theorem KleinPresentation.value (h : KleinPresentation Y) :
    first Y = objective basepoint := by
  obtain ⟨e⟩ := h.isometry
  exact first_eq e

theorem presentation_unique {Z : Type} [MetricSpace Z] (h : KleinPresentation Y)
    (k : KleinPresentation Z) : Nonempty (Y ≃ᵢ Z) := by
  obtain ⟨e⟩ := h.isometry
  obtain ⟨f⟩ := k.isometry
  exact ⟨e.trans f.symm⟩

#print axioms forget_rigid
#print axioms KleinPresentation.isometry
#print axioms KleinPresentation.value
#print axioms presentation_unique
end
end Klein.Hexagonal.KleinMap
