import LBUnitary
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count

/-! # The common area measure on the cut surface -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000


def turn (σ : Equiv.Perm Face) : Face ≃ᵐ Face :=
  ⟨σ,measurable_of_countable _,measurable_of_countable _⟩

theorem preserves (σ : Equiv.Perm Face) :
    MeasurePreserving (turn σ) Measure.count Measure.count := by
  refine ⟨(turn σ).measurable,?_⟩
  ext s hs
  have e : (turn σ) ⁻¹' s = (turn σ).symm '' s := by
    ext i
    exact ⟨fun u => ⟨turn σ i,u,(turn σ).symm_apply_apply _⟩,by rintro ⟨x,hx,rfl⟩;simpa using hx⟩
  rw [Measure.map_apply (turn σ).measurable hs,e]
  exact Measure.count_injective_image (turn σ).symm.injective s

structure Chamber {S : Type} [MeasurableSpace S] (μ : Measure S) where
  T : Type
  [measurable : MeasurableSpace T]
  area : Measure T
  [finite : IsFiniteMeasure area]
  point : T → KDensity.Point
  area_formula : area.real Set.univ = π/42
  cut : S ≃ᵐ (Face × T)
  split : MeasurePreserving cut μ (Measure.count.prod area)

namespace Chamber
attribute [local instance] Chamber.measurable Chamber.finite
variable {S : Type} [MeasurableSpace S] {μ : Measure S} (a : Chamber μ)

def action (σ : Equiv.Perm Face) :=
  a.cut.trans (((turn σ).prodCongr (MeasurableEquiv.refl a.T)).trans a.cut.symm)

theorem action_at (σ : Equiv.Perm Face) (x : S) :
    a.cut (a.action σ x) = (σ (a.cut x).1,(a.cut x).2) := by
  change a.cut (a.cut.symm _) = _
  rw [MeasurableEquiv.apply_symm_apply]
  rfl

theorem iso (σ : Equiv.Perm Face) : MeasurePreserving (a.action σ) μ μ :=
  (a.split.symm).comp (((preserves σ).prod (MeasurePreserving.id a.area)).comp a.split)

include a in
theorem area_total : μ.real Set.univ = 8*π := by
  have e := a.split.map_eq
  have q : μ Set.univ = ((Measure.count : Measure Face).prod a.area) Set.univ := by
    rw [← e,Measure.map_apply a.cut.measurable MeasurableSet.univ,Set.preimage_univ]
  rw [measureReal_def,q,← Set.univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul]
  rw [show (a.area Set.univ).toReal = π/42 from a.area_formula]
  norm_num [Measure.count_univ,Face]
  ring

#print axioms area_total
end Chamber

end
end Klein.Stability.Tiles.Atlas

