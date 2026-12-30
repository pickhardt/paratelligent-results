import RSelect
import RQuot
import Mathlib.MeasureTheory.Measure.Regular

/-! Facewise non-increase of area on compact sets and equality of total
areas imply preservation of the full measure. Each face already uses all
the mass above its image. Thus extra representatives in different faces
occur only over a null set. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2550000
set_option maxRecDepth 30000

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

variable {S B H : Type} [TopologicalSpace S] [MeasurableSpace S] [MeasurableSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure S} {ν : Measure B}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : ℝ} {a : Triangulation H μ ν g}
  {f : S → KleinCurve}

structure FaceArea (a : Triangulation H μ ν g) (f : S → KleinCurve) where
  area : Measure KleinCurve
  [finite : IsFiniteMeasure area]
  total : area.real Set.univ = 8 * Real.pi
  label : Continuous a.label
  injective : ∀ x y, a.label x = a.label y → f x = f y → x = y
  local_area : ∀ (i : Symmetry.G) (E : Set S), IsCompact E →
    (∀ x ∈ E, a.label x = i) → area (f '' E) ≤ μ E

attribute [local instance] FaceArea.finite

namespace FaceArea

variable (A : FaceArea a f)
theorem mass : A.area Set.univ = μ Set.univ :=
  (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (A.total.trans a.chamber.area_total.symm)

variable [CompactSpace S] [T2Space S] [BorelSpace S]

omit [CompactSpace S] in
theorem compact_bound (E : Set S) (h : IsCompact E) : A.area (f '' E) ≤ μ E := by
  let e := fun i : Symmetry.G => E ∩ {x | a.label x = i}
  have eq : ⋃ i, e i = E := by ext x; simp [e]
  have compact (i) : IsCompact (e i) :=
    h.inter_right (isClosed_eq A.label continuous_const)
  have disj : Pairwise (Function.onFun Disjoint e) := by
    intro i j ne
    exact Set.disjoint_left.mpr (fun _ hx hy => ne (hx.2.symm.trans hy.2))
  calc
    A.area (f '' E) = A.area (⋃ i, f '' e i) := by rw [← Set.image_iUnion,eq]
    _ ≤ ∑' i, A.area (f '' e i) := measure_iUnion_le _
    _ ≤ ∑' i, μ (e i) := ENNReal.tsum_le_tsum
      (fun i => A.local_area i _ (compact i) (fun _ hx => hx.2))
    _ = μ E := by rw [← measure_iUnion disj (fun i => (compact i).isClosed.measurableSet),eq]

variable (hc : Continuous f) (hs : Function.Surjective f)
include hc hs

theorem preimage_bound (E : Set KleinCurve) (he : MeasurableSet E) :
    A.area E ≤ μ (f ⁻¹' E) := by
  letI : CompactSpace KleinCurve := isCompact_univ_iff.mp
    (by rw [← Set.image_preimage_eq Set.univ hs];exact (isCompact_univ.image hc))
  rw [he.measure_eq_iSup_isCompact A.area]
  refine iSup_le fun K => iSup_le fun hk => iSup_le fun ck => ?_
  have c : IsCompact (f ⁻¹' K) := (ck.isClosed.preimage hc).isCompact
  have l := A.compact_bound _ c
  rw [Set.image_preimage_eq K hs] at l
  exact l.trans (measure_mono (Set.preimage_mono hk))

theorem preimage_area (E : Set KleinCurve) (he : MeasurableSet E) :
    μ (f ⁻¹' E) = A.area E := by
  apply le_antisymm _ (A.preimage_bound hc hs E he)
  have u : MeasurableSet (f ⁻¹' E) := he.preimage hc.measurable
  apply ENNReal.le_of_add_le_add_right (measure_ne_top A.area Eᶜ)
  calc
    μ (f ⁻¹' E) + A.area Eᶜ ≤ μ (f ⁻¹' E) + μ (f ⁻¹' E)ᶜ :=
      add_le_add le_rfl (A.preimage_bound hc hs _ he.compl)
    _ = μ Set.univ := measure_add_measure_compl u
    _ = A.area E + A.area Eᶜ := by rw [measure_add_measure_compl he,A.mass]

theorem preserves : MeasurePreserving f μ A.area :=
  ⟨hc.measurable,Measure.ext fun E he =>
    (Measure.map_apply hc.measurable he).trans (A.preimage_area hc hs E he)⟩

include A in
theorem excess (i : Symmetry.G) :
    ∀ᵐ x ∂μ, f x ∈ f '' {y | a.label y = i} → a.label x = i := by
  let E := {y | a.label y = i}
  have c : IsClosed E := isClosed_eq A.label continuous_const
  have m := (c.isCompact.image hc).isClosed.measurableSet
  have n : μ (f ⁻¹' (f '' E) \ E) = 0 := by
    rw [measure_diff (Set.subset_preimage_image f E) c.measurableSet.nullMeasurableSet
      (measure_ne_top μ E),A.preimage_area hc hs _ m]
    exact tsub_eq_zero_of_le (A.local_area i E c.isCompact (fun _ h => h))
  apply ae_iff.mpr
  apply measure_mono_null _ n
  intro x h
  exact _root_.not_imp.mp h

include A in
theorem singleton : ∀ᵐ x ∂μ, ∀ y, f y = f x → y = x := by
  filter_upwards [ae_all_iff.mpr (A.excess hc hs)] with x hx
  intro y e
  exact A.injective y x (hx (a.label y) ⟨y,rfl,e⟩).symm e

#print axioms preserves
#print axioms singleton
end FaceArea
end
end Klein.Stability.Tiles.Triangulation
