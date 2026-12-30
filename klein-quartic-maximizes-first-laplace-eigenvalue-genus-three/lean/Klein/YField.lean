import YSeed
import YFrame
import YScale
import YPull

/-! # A single system of coefficients for the two collars
The choice of coefficients is made on the compact surface.
Its pullback then controls the annular norm and the signed shear. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric
open ComplexTest StripField Klein.Core

open ComplexColumn
variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)

def coordinates : Parts →ₗ[ℝ] (Fin 6 → ℂ) := (seed_rep s).choose

theorem seed_formula (y : Parts) (x : Faces) :
    (generator s).seed.field y x = bel (item x.1).sign
      ((_root_.deriv ((s.analysis.realized u).tiling.chambers.layout.frame x).atZ 0)^2 *
        quadratic u (coordinates s y) (place x.1 x.2.val)) := by
  have a := (seed_rep s).choose_spec y x
  rw [basePoly,canonical_disk u (place_in _ x.2.property.1)] at a
  exact a

theorem shear_size (y : Parts) (p : StripPoint) :
    ‖(generator s).seed.field y (shearChart u p)‖ =
      (1-‖tube.F p‖^2)^2 * ‖quadratic u (coordinates s y) (tube.F p)‖ := by
  rw [seed_formula,field_size,frame_at]
  exact (quadratic_invariant u _ (tube.inside p) (shear_lift u p)).symm

def coefficient : Parts →ₗ[ℝ] (ℂ → ℂ) :=
  (stripDifferential u).comp (coordinates s)

theorem shear_formula (z : Parts) :
    ∀ᵐ p ∂rectangle (collar g),
      ((collar g).density p.2 ^ 2) • (generator s).seed.field z (shearChart u p) =
        ((halfBand u g).fixed.axes p).harmonic (coefficient s z (flatPoint p)) := by
  filter_upwards [rectangle_ae g,(halfBand u g).fixed.change] with p hp change
  obtain ⟨φ,d,e,r,dx,dy⟩ := change
  have t := Strip.core hp
  obtain ⟨h,k,hk,l,f⟩ := frame_match s p hp (shearChart u p)
    ((halfBand u g).fixed.axes p) φ d e r dx dy
  rw [cover_sx p t,(cover_local p t).self_of_nhds,Function.comp_apply] at f
  have tr := quadratic_deck u (coordinates s z) hk (tube.inside p)
  rw [l,(cover_local p t).self_of_nhds,Function.comp_apply] at tr
  rw [seed_formula]
  exact axial_identity _ _ h _ _ _ _ _ _ f tr

#print axioms shear_size
#print axioms shear_formula
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
