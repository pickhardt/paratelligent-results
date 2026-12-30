import SixteenSheets

/-! # Change of variables with multiplicity on a compact band

On an injective compact piece, transport the restricted measure and
pull the test function back along the continuous inverse. The formula
for compact unions follows by inclusion and exclusion, both on the
domain and in every fiber. The induction uses relative neighborhoods
in the compact set, so the ambient space need not be locally compact.
-/
namespace Bolza.Tube
open Set Filter Topology MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000

namespace FiberIntegral
variable {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure Y} {ν : Measure X} {L : X → Finset Y} {f g : Y → ℝ}

def total (L : X → Finset Y) (f : Y → ℝ) (x : X) := ∑ y ∈ L x, f y

def Valid (μ : Measure Y) (ν : Measure X) (L : X → Finset Y) (f : Y → ℝ) : Prop :=
  Integrable f μ ∧ Integrable (total L f) ν ∧
    (∫ x, total L f x ∂ν) = ∫ y, f y ∂μ

theorem Valid.add (hf : Valid μ ν L f) (hg : Valid μ ν L g) :
    Valid μ ν L (f + g) := by
  have h : total L (f + g) = total L f + total L g := by
    funext x
    simp only [total, Pi.add_apply, Finset.sum_add_distrib]
  unfold Valid
  rw [h]
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  rw [integral_add' hf.1 hg.1, integral_add' hf.2.1 hg.2.1, hf.2.2, hg.2.2]

theorem Valid.sub (hf : Valid μ ν L f) (hg : Valid μ ν L g) :
    Valid μ ν L (f - g) := by
  have h : total L (f - g) = total L f - total L g := by
    funext x
    simp only [total, Pi.sub_apply, Finset.sum_sub_distrib]
  unfold Valid
  rw [h]
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  rw [integral_sub' hf.1 hg.1, integral_sub' hf.2.1 hg.2.1, hf.2.2, hg.2.2]

theorem Valid.union {a b : Set Y} (ha : Valid μ ν L (a.indicator f))
    (hb : Valid μ ν L (b.indicator f)) (hab : Valid μ ν L ((a ∩ b).indicator f)) :
    Valid μ ν L ((a ∪ b).indicator f) := by
  have eq : (a ∪ b).indicator f =
      a.indicator f + b.indicator f - (a ∩ b).indicator f := by
    funext y
    by_cases h₁ : y ∈ a <;> by_cases h₂ : y ∈ b <;> simp [h₁, h₂]
  rw [eq]
  exact (ha.add hb).sub hab

variable {s t : Set Y} {p : Y → X}

omit [MeasurableSpace Y] [MeasurableSpace X] in
theorem identity [Nonempty Y] (hL : ∀ x y, y ∈ L x ↔ y ∈ s ∧ p y = x)
    (ht : t ⊆ s) (hi : InjOn p t) :
    total L (t.indicator g) = (p '' t).indicator (g ∘ Function.invFunOn p t) := by
  funext x
  unfold total
  by_cases hx : x ∈ p '' t
  · rw [indicator_of_mem hx]
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Function.comp_apply, hi.leftInvOn_invFunOn hy, Finset.sum_eq_single y,
      indicator_of_mem hy]
    · intro z hz ne
      exact indicator_of_not_mem (fun h => ne (hi h hy ((hL _ _).mp hz).2)) _
    · exact fun h => (h ((hL _ _).mpr ⟨ht hy, rfl⟩)).elim
  · rw [indicator_of_not_mem hx]
    exact Finset.sum_eq_zero fun y hy =>
      indicator_of_not_mem (fun h => hx ⟨y, h, ((hL _ _).mp hy).2⟩) _

variable [TopologicalSpace Y] [T2Space Y] [BorelSpace Y]
    [TopologicalSpace X] [T2Space X] [BorelSpace X]

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y] [T2Space Y] in
theorem inverse [Nonempty Y] (hp : Continuous p) (hc : IsCompact t) (hi : InjOn p t) :
    ContinuousOn (Function.invFunOn p t) (p '' t) := by
  rw [continuousOn_iff_isClosed]
  intro u hu
  refine ⟨p '' (t ∩ u), ((hc.inter_right hu).image hp).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    rw [mem_preimage, hi.leftInvOn_invFunOn hy] at hx
    exact ⟨⟨y, ⟨hy, hx⟩, rfl⟩, y, hy, rfl⟩
  · rintro ⟨⟨y, ⟨hy, hyu⟩, rfl⟩, hx⟩
    exact ⟨by rw [mem_preimage, hi.leftInvOn_invFunOn hy]; exact hyu, hx⟩

theorem piece [Nonempty Y] (hp : Continuous p)
    (ha : ∀ A, MeasurableSet A → A ⊆ s → InjOn p A → ν (p '' A) = μ A)
    (hL : ∀ x y, y ∈ L x ↔ y ∈ s ∧ p y = x)
    (hg : ContinuousOn g s) (hμ : μ s ≠ ⊤) (ht : t ⊆ s) (hc : IsCompact t)
    (hi : InjOn p t) : Valid μ ν L (t.indicator g) := by
  have mt := hc.measurableSet
  have mx := (hc.image hp).measurableSet
  have map : Measure.map p (μ.restrict t) = ν.restrict (p '' t) := by
    ext u hu
    have m := hp.measurable hu
    rw [Measure.map_apply hp.measurable hu, Measure.restrict_apply m, Measure.restrict_apply hu,
      ← image_preimage_inter, ha _ (m.inter mt) (inter_subset_right.trans ht)
        (hi.mono inter_subset_right)]
  have f : ContinuousOn (g ∘ Function.invFunOn p t) (p '' t) :=
    hg.comp (inverse hp hc hi) (fun _ h => ht (Function.invFunOn_mem h))
  have fm := f.aestronglyMeasurable (μ := ν) mx
  rw [← map] at fm
  have i : IntegrableOn g t μ := by
    haveI : IsFiniteMeasure (μ.restrict t) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (measure_ne_top_of_subset ht hμ)⟩
    have k := ContinuousOn.integrableOn_compact (μ := μ.restrict t) hc (hg.mono ht)
    simpa only [IntegrableOn, Measure.restrict_restrict mt, inter_self] using k
  have eq : EqOn ((g ∘ Function.invFunOn p t) ∘ p) g t := by
    intro y hy
    simp only [Function.comp_apply, hi.leftInvOn_invFunOn hy]
  unfold Valid
  rw [identity hL ht hi, integrable_indicator_iff mt, integrable_indicator_iff mx,
    integral_indicator mt, integral_indicator mx, IntegrableOn, IntegrableOn, ← map,
    integrable_map_measure fm hp.measurable.aemeasurable, integral_map hp.measurable.aemeasurable fm]
  exact ⟨i, (integrableOn_congr_fun eq mt).mpr i, setIntegral_congr_fun mt eq⟩

/- A local compact neighborhood may be taken relative to the band. -/
omit [MeasurableSpace Y] [BorelSpace Y] in
theorem compact_patch (hs : IsCompact s) {y : Y} (hy : y ∈ s) {u : Set Y} (hu : u ∈ 𝓝 y) :
    ∃ v ∈ 𝓝[s] y, IsCompact v ∧ v ⊆ u := by
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have e : Subtype.val ⁻¹' u ∈ 𝓝 (⟨y, hy⟩ : s) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hu
  obtain ⟨k, ⟨hk, hc⟩, hku⟩ := (compact_basis_nhds _).mem_iff.mp e
  refine ⟨Subtype.val '' k, ?_, hc.image continuous_subtype_val, image_subset_iff.mpr hku⟩
  rw [nhdsWithin_eq_map_subtype_coe hy, mem_map]
  exact mem_of_superset hk (subset_preimage_image _ _)

/- Compact induction turns an identity on injective patches into an identity on the band. -/
omit [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [TopologicalSpace X] in
theorem patch_induction (hs : IsCompact s) (hl : ∀ y, ∃ u ∈ 𝓝 y, InjOn p u)
    (P : Set Y → Prop) (h₀ : P ∅)
    (join : ∀ a b, P a → P b → P (a ∩ b) → P (a ∪ b))
    (locality : ∀ t, t ⊆ s → IsCompact t → InjOn p t → P t) : P s := by
  let Q := fun u : Set Y => ∃ v, u ⊆ v ∧ IsCompact v ∧
    ∀ t, t ⊆ s → IsCompact t → t ⊆ v → P t
  have start : Q ∅ := by
    refine ⟨∅, Subset.rfl, isCompact_empty, ?_⟩
    intro t _ _ ht
    rwa [subset_empty_iff.mp ht]
  have add : ∀ ⦃a b⦄, Q a → Q b → Q (a ∪ b) := by
    rintro a b ⟨u, ha, hu, g⟩ ⟨v, hb, hv, h⟩
    refine ⟨u ∪ v, union_subset_union ha hb, hu.union hv, ?_⟩
    intro t ht hc hsub
    have iu := hc.inter_right hu.isClosed
    have iv := hc.inter_right hv.isClosed
    have gu := g _ (inter_subset_left.trans ht) iu inter_subset_right
    have gv := h _ (inter_subset_left.trans ht) iv inter_subset_right
    have both := g _ (inter_subset_left.trans (inter_subset_left.trans ht))
      (iu.inter_right iv.isClosed) (inter_subset_left.trans inter_subset_right)
    have r := join _ _ gu gv both
    rwa [← inter_union_distrib_left, inter_eq_self_of_subset_left hsub] at r
  have near : ∀ y ∈ s, ∃ t ∈ 𝓝[s] y, Q t := by
    intro y hy
    obtain ⟨u, hu, hi⟩ := hl y
    obtain ⟨v, hv, hc, sub⟩ := compact_patch hs hy hu
    exact ⟨v, hv, v, Subset.rfl, hc,
      fun t ht ht' htv => locality t ht ht' (hi.mono (htv.trans sub))⟩
  have q : Q s := hs.induction_on start (by
    rintro a b h ⟨v,hb,hv,g⟩
    exact ⟨v,h.trans hb,hv,g⟩) add near
  obtain ⟨_,sub,_,h⟩ := q
  exact h s Subset.rfl hs sub

end FiberIntegral

open FiberIntegral

variable {Y X : Type} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  {s : Set Y} {p : Y → X} {μ : Measure Y} {ν : Measure X}

/-- Integrating the sum over the fiber counts all sheets, even when their images overlap.
The input measure identity is required only for sets on which the projection is injective. -/
theorem area_fibers (hs : IsCompact s) (hp : Continuous p)
    (hl : ∀ y, ∃ u ∈ 𝓝 y, InjOn p u)
    (ha : ∀ A, MeasurableSet A → A ⊆ s → InjOn p A → ν (p '' A) = μ A)
    (L : X → Finset Y) (hL : ∀ x y, y ∈ L x ↔ y ∈ s ∧ p y = x)
    (g : Y → ℝ) (hg : ContinuousOn g s) (hμ : μ s ≠ ⊤) :
    Integrable (fun x => ∑ y ∈ L x, g y) ν ∧
      (∫ x, ∑ y ∈ L x, g y ∂ν) = ∫ y in s, g y ∂μ := by
  have empty : Valid μ ν L ((∅ : Set Y).indicator g) := by
    have z : total L ((∅ : Set Y).indicator g) = fun _ => 0 := by
      funext x
      simp [total]
    simp [Valid, z, show total L (fun _ => (0:ℝ)) = (fun _ => 0) by
      funext x; simp [total]]
  have v : Valid μ ν L (s.indicator g) := by
    refine patch_induction hs hl (fun t => Valid μ ν L (t.indicator g)) empty
      (fun _ _ => Valid.union) ?_
    intro t ht hc hi
    rcases t.eq_empty_or_nonempty with rfl | ⟨y, _⟩
    · exact empty
    · letI : Nonempty Y := ⟨y⟩
      exact piece hp ha hL hg hμ ht hc hi
  have eq : total L (s.indicator g) = fun x => ∑ y ∈ L x, g y := by
    funext x
    exact Finset.sum_congr rfl fun y hy => indicator_of_mem ((hL x y).mp hy).1 g
  have hv := v.2
  rwa [eq, integral_indicator hs.measurableSet] at hv

#print axioms area_fibers
end
end Bolza.Tube
