import YSeedFrame

/-! # The seed on the actual chambers
The layout centers are precisely the placed sector points. This
identifies all six coefficients using the chosen uniformization. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000
set_option synthInstance.maxHeartbeats 160000
open Hurwitz DeckFrame Broken

variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)

theorem seed_center (x : Faces) :
    (s.analysis.realized u).tiling.chambers.layout.center x = place x.1 x.2.val := by
  let c := s.analysis.standard
  let e := u.data.edge.metric.projection c
  have h := e.center_eq c x
  change (e.chambers c).layout.center x = _
  rw [h]
  change place x.1 (diskCoord (chamber.pointAt x)) = _
  rw [Standard.trial]

theorem seed_rep :
    ∃ C : Parts →ₗ[ℝ] (Fin 6 → ℂ), ∀ y (x : Faces),
      (generator s).seed.field y x = bel (item x.1).sign
        ((_root_.deriv ((s.analysis.realized u).tiling.chambers.layout.frame x).atZ 0)^2 *
          basePoly u (C y) (place x.1 x.2.val)) := by
  obtain ⟨C,h⟩ := tiling_coeff (s.analysis.realized u).tiling
  refine ⟨C,fun y x => ?_⟩
  have v := h y x
  dsimp only at v
  rw [seed_center] at v
  exact v

#print axioms seed_rep
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
