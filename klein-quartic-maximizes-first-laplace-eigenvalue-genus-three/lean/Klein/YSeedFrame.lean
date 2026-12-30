import YSeedBasis

/-! # Expression in the holomorphic disk before changing to the strip

The two orientation changes in a chart cancel, leaving a single
complex derivative on each canonical differential. The product of
two differentials therefore carries the square of that derivative. -/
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

variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {m : Measure S} [IsFiniteMeasure m]
  {ν' : Measure B} [IsFiniteMeasure ν'] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H m ν' g}

private theorem orient_scalar (e : Bool) (w : ℂ) (p : Triple) :
    orientTriple e (direct e w • orientTriple e p) = w • p := by
  funext i
  cases e <;> simp [orientTriple,direct_value]

theorem frame_canonical (d : Triangulation.Uniformizer) (f : Motion) (e : Bool) :
    canonical (orientTriple e (d.chart f e 0))
      (orientTriple e (Symmetry.Canonical.velocity (d.chart f e) 0)) =
    _root_.deriv f.atZ 0 • canonical (d.F f.origin) (Symmetry.Canonical.velocity d.F f.origin) := by
  have h : HasDerivAt f.atZ (_root_.deriv f.atZ 0) (direct e 0) := by
    rw [map_zero]
    exact f.center_deriv.differentiableAt.hasDerivAt
  have c := d.chart_velocity f e (z:=0) (by simp) h
  rw [c,map_zero,f.zero,d.chart_zero,orient_twice,orient_scalar]
  simpa only [one_smul,one_mul,zero_smul,add_zero] using
    (d.jet_of_inside f.origin f.inside).scale one_ne_zero (_root_.deriv f.atZ 0) 0

variable [CompactSpace S] [T2Space S] [BorelSpace S]

theorem canonical_on_face (t : Tiling a) (x : S) :
    let r := t.chambers.layout
    let f := r.frame x
    let F := r.cover.disk.F
    t.plane.quartic.forms.v x = _root_.deriv f.atZ 0 •
      canonical (F (r.center x)) (Symmetry.Canonical.velocity F (r.center x)) := by
  let r := t.chambers.layout
  have k := frame_canonical r.cover.disk (r.frame x) (a.light x)
  rw [r.frame_origin] at k
  change canonical (orientTriple (a.light x)
    (r.cover.disk.chart (r.frame x) (a.light x) (↑(0:ℝ))))
    (orientTriple (a.light x) (Symmetry.Canonical.velocity
      (r.cover.disk.chart (r.frame x) (a.light x)) 0)) = _
  rw [Complex.ofReal_zero]
  exact k

theorem tiling_coeff (t : Tiling a) :
    ∃ C : Parts →ₗ[ℝ] (Fin 6 → ℂ), ∀ y x,
      let r := t.chambers.layout
      let F := r.cover.disk.F
      t.generator.seed.field y x = bel (a.light x) ((_root_.deriv (r.frame x).atZ 0)^2 *
        ∑ j, C y j * productAt
          (canonical (F (r.center x)) (Symmetry.Canonical.velocity F (r.center x))) j) := by
  obtain ⟨C,h⟩ := plane_coords t.plane
  refine ⟨C,fun y x => ?_⟩
  dsimp only
  rw [Tiling.generator,h,canonical_on_face,mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by rw [product_smul,mul_left_comm]

#print axioms tiling_coeff
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
