import XFrame
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The inverse identity on the strip
The area formula and the inverse identity on the surface suffice.
On a conull Borel subset the coordinate has a measurable, injective
representative. Lusin–Souslin makes its image measurable, so the reverse
identity holds on a conull subset of the rectangle. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Hurwitz DeckFrame

private theorem full_image {g : ℝ} (k : Strip μ (collar g)) :
    ∀ᵐ p ∂Measure.map k.coord (μ.restrict k.region), k.chart p ∈ k.region ∧
      k.coord (k.chart p) = p := by
  let m := μ.restrict k.region
  let f := k.regular.mk k.coord
  have v : ∀ᵐ z ∂m, z ∈ k.region ∧ k.coord z = f z ∧ k.chart (f z) = z := by
    filter_upwards [ae_restrict_mem k.measurable,k.regular.ae_eq_mk,k.inverse]
      with z hz e h
    exact ⟨hz,e,by rw [← show k.coord z = f z from e]; exact h⟩
  obtain ⟨B,sub,mb,nb⟩ := exists_measurable_superset_of_null (ae_iff.mp v)
  have good (z : Faces) (hz : z ∈ Bᶜ) :
      z ∈ k.region ∧ k.coord z = f z ∧ k.chart (f z) = z :=
    by_contradiction (fun h => hz (sub h))
  have inj : Set.InjOn f Bᶜ := by
    intro x hx y hy e
    exact (good _ hx).2.2.symm.trans ((congrArg k.chart e).trans (good _ hy).2.2)
  haveI : PolishSpace sector := sector_compact.isClosed.polishSpace
  have im : MeasurableSet (f '' Bᶜ) := mb.compl.image_of_measurable_injOn k.regular.measurable_mk inj
  have c : ∀ᵐ z ∂m, z ∈ Bᶜ := by
    rw [ae_iff]
    simpa using nb
  have a : ∀ᵐ p ∂Measure.map k.coord m, p ∈ f '' Bᶜ := by
    apply (ae_map_iff k.regular im).mpr
    filter_upwards [c] with z hz
    exact ⟨z,hz,(good z hz).2.1.symm⟩
  filter_upwards [a] with p hp
  obtain ⟨z,hz,rfl⟩ := hp
  obtain ⟨hz',e,h⟩ := good z hz
  rw [h]
  exact ⟨hz',e⟩

theorem inChart (g : ℝ) (k : Strip μ (collar g)) :
    ∀ᵐ p ∂rectangle (collar g), k.chart p ∈ k.region ∧ k.coord (k.chart p) = p := by
  have h := full_image k
  have meas : Measurable (jac (collar g)) :=
    ((k.density.comp measurable_snd).pow_const 2).ennreal_ofReal
  rw [k.area,ae_withDensity_iff meas] at h
  filter_upwards [h,rectangle_ae g] with p hp r
  exact hp (ENNReal.ofReal_pos.mpr (pow_pos (collar_density_pos g r) 2)).ne'

def stripFrame (q : Tube) (g : ℝ) (k : Strip μ (collar g))
    (h : ∀ᵐ p ∂rectangle (collar g), Related gamma (q.F p) (place (k.chart p).1 (k.chart p).2.val)) :
    StripData q g := frame q g k h (inChart g k)

#print axioms inChart
#print axioms stripFrame

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

