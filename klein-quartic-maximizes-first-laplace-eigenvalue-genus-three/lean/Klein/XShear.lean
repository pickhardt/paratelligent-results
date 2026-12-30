import XAxes
import XDisk
import XSection

/-! # The shear identities from geometric chart changes
A transition gives a local lift into the chamber, with its two coordinate
vectors expressed in the chamber frame. Periodicity identifies the two
germs of the lifted column. The shear identities then follow by the
chain rule, without a further hypothesis on the projected eigenmodes. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Broken Hurwitz DeckFrame
set_option synthInstance.maxHeartbeats 160000

structure StripData (q : Tube) (g : ℝ) where
  strip : Strip μ (collar g)
  axes : StripPoint → Axial
  inChart : ∀ᵐ p ∂rectangle (collar g),
    strip.chart p ∈ strip.region ∧ strip.coord (strip.chart p) = p
  change : ∀ᵐ p ∂rectangle (collar g),
    let z := strip.chart p
    ∃ φ : StripPoint → ℂ, DifferentiableAt ℝ φ p ∧ φ p = z.2.val ∧
      (∀ᶠ t in 𝓝 p, Related gamma (q.F t) (place z.1 (φ t))) ∧
      fderiv ℝ φ p sx = ((collar g).density p.2 * factor z.2.val) •
        (((axes p).c:ℂ) + (axes p).s * Complex.I) ∧
      fderiv ℝ φ p sy = (axes p).sign • (Complex.I * fderiv ℝ φ p sx)

private theorem same_germ {v : ℂ → Vec} (h : Periodic v) (q : Tube)
    {φ : StripPoint → ℂ} {p : StripPoint} {z : Faces}
    (d : DifferentiableAt ℝ φ p) (e : φ p = z.2.val)
    (r : ∀ᶠ t in 𝓝 p, Related gamma (q.F t) (place z.1 (φ t))) (i : ComplexTest.I) :
    ∀ᶠ t in 𝓝 p, component (v ∘ q.F) i t = (v ∘ place z.1) (φ t) i := by
  have u : ‖φ p‖ < 1 := by
    rw [e]
    exact (sector_radius z.2.property).trans_lt (by norm_num)
  filter_upwards [r,d.continuousAt.norm.eventually (gt_mem_nhds u)] with t ht lt
  exact congrArg (fun w : Vec => w i) (h _ _ (q.inside t) (place_in _ lt) ht)

theorem StripData.jets {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)
    (q : Tube) (a : Lifted g) (h : SmoothChart s.coding s.analysis.tiling.projected a.P)
    (d : StripData q g) (i : ComplexTest.I) :
    ∀ᵐ p ∂rectangle (collar g),
      let dx := s.analysis.tiling.eval.dx s.analysis.tiling.projected (d.strip.chart p) i
      let dy := s.analysis.tiling.eval.dy s.analysis.tiling.projected (d.strip.chart p) i
      (a.sectionAt q i).x p.1 p.2 = (d.axes p).x ((collar g).density p.2) dx dy ∧
      (a.sectionAt q i).y p.1 p.2 = (d.axes p).y ((collar g).density p.2) dx dy := by
  filter_upwards [d.change] with p hp
  obtain ⟨φ,t,e,l,dx,dy⟩ := hp
  have b := gradient_at s h a.charts (d.strip.chart p)
  have r : (⟨i.val % 8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  dsimp only
  rw [b.1,b.2,a.section_x,a.section_y,r]
  exact axes_eq a.charts p i (d.strip.chart p) _ _ t e
    (same_germ a.periodic q (z:=d.strip.chart p) t e l i) dx dy

#print axioms StripData.jets

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

