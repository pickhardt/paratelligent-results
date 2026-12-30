import KleinHalf

/-! # Coordinates on the quartic image of the half collar -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

open ComplexTest
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

private theorem count_matrix (s : Set (Fin 3 → Fin 3 → ℂ)) :
    MeasurableSpace.CountablySeparated s := by
  haveI : MeasurableSpace.CountablySeparated (Fin 3 → Fin 3 → ℂ) := by infer_instance
  infer_instance

local instance : MeasurableSpace.CountablySeparated KleinCurve :=
  count_matrix {A : M | ∃ p, Cone p ∧ A = projector p}

variable (u : UpperUniformization)
def patchSet := inCurve u '' half

theorem patch_meas : MeasurableSet (patchSet u) :=
  half_meas.image_of_measurable_injOn (curve_cont u).measurable (half_inj u)

open Classical in
def fromCurve (z : KleinCurve) : StripPoint :=
  if z ∈ patchSet u then Function.invFunOn (inCurve u) half z else 0

theorem fromCurve_left {x : StripPoint} (h : x ∈ half) : fromCurve u (inCurve u x) = x := by
  rw [fromCurve,if_pos (show inCurve u x ∈ patchSet u from ⟨x,h,rfl⟩)]
  exact (half_inj u).leftInvOn_invFunOn h

theorem fromCurve_right {z : KleinCurve} (h : z ∈ patchSet u) : inCurve u (fromCurve u z) = z := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [fromCurve_left u hx]

theorem fromCurve_slice (E : Set StripPoint) :
    fromCurve u ⁻¹' E ∩ patchSet u = inCurve u '' (E ∩ half) := by
  ext z
  constructor
  · rintro ⟨hz,x,hx,rfl⟩
    exact ⟨x,⟨fromCurve_left u hx ▸ (show fromCurve u (inCurve u x) ∈ E from hz),hx⟩,rfl⟩
  · rintro ⟨x,⟨he,hx⟩,rfl⟩
    exact ⟨by rwa [Set.mem_preimage,fromCurve_left u hx],x,hx,rfl⟩

theorem fromCurve_meas : Measurable (fromCurve u) := by
  intro E h
  have l : MeasurableSet (fromCurve u ⁻¹' E ∩ patchSet u) := by
    rw [fromCurve_slice]
    exact (h.inter half_meas).image_of_measurable_injOn (curve_cont u).measurable
      ((half_inj u).mono Set.inter_subset_right)
  have j : fromCurve u ⁻¹' E = (fromCurve u ⁻¹' E ∩ patchSet u) ∪
      ((fun _ : KleinCurve => (0:StripPoint)) ⁻¹' E ∩ (patchSet u)ᶜ) := by
    ext z
    by_cases t : z ∈ patchSet u
    · simp [t]
    · simp [fromCurve,t]
  rw [j]
  exact l.union ((measurable_const h).inter (patch_meas u).compl)

#print axioms fromCurve_meas
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
