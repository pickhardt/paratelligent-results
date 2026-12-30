import KleinEmbedding
import XGeometry

/-! # The open-closed rectangle used by the shear -/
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

def half := Set.Ioc 0 (mark 18) ×ˢ Set.Ioc 0 width
theorem half_meas : MeasurableSet half := measurableSet_Ioc.prod measurableSet_Ioc

def inCurve (u : UpperUniformization) (p : StripPoint) := u.data.disk.point (tube.F p)

theorem curve_cont (u : UpperUniformization) : Continuous (inCurve u) := by
  have h : inCurve u = (u.data.edge.disk.mapDisk ∘ tube.F) := by
    funext p
    exact (u.data.disk.reads _ (tube.inside p)).symm
  rw [h]
  exact u.data.edge.disk.map_cont.comp_continuous tube.smooth.continuous
    (fun p => mem_ball_zero_iff.mpr (tube.inside p))

open private invert from XCollars

theorem half_inj (u : UpperUniformization) : Set.InjOn (inCurve u) half := by
  intro x hx y hy h
  obtain ⟨r,hr,a⟩ := invert narrow (Set.Ioc_subset_Icc_self hx.2)
  obtain ⟨t,ht,b⟩ := invert narrow (Set.Ioc_subset_Icc_self hy.2)
  have j : pointR x.1 r = tube.F x := by rw [pointR,a]
  have k : pointR y.1 t = tube.F y := by rw [pointR,b]
  have l : Related gamma (pointR x.1 r) (pointR y.1 t) := by
    rw [j,k]
    exact (u.data.exact_fibers (tube.inside x) (tube.inside y)).mp h
  obtain ⟨e,f⟩ := band_injective u.data.edge hx.1 hy.1 (abs_le.mpr hr) (abs_le.mpr ht) l
  exact Prod.ext e (a.symm.trans (f.symm ▸ b))

def bandArea (g : ℝ) := (rectangle (collar g)).withDensity (jac (collar g))

theorem supported (g : ℝ) : ∀ᵐ p ∂bandArea g, p ∈ half := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  rw [rectangle,Measure.prod_restrict]
  exact ae_restrict_mem half_meas

#print axioms half_inj
#print axioms supported

instance bandSigma (g : ℝ) : SigmaFinite (bandArea g) := by
  unfold bandArea rectangle
  apply MeasureTheory.SigmaFinite.withDensity_of_ne_top'
  exact fun _ => ENNReal.ofReal_ne_top



end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
