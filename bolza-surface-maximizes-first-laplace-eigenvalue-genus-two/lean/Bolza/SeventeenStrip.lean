import SeventeenStripDefs
import SeventeenMeasure

/-! # The area measure on the cyclic quotient

The density only depends on the signed transverse coordinate.
Consequently it passes unchanged through the quotient of the axis. -/
namespace Bolza.Tube
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000

variable {S : Type} {a : ℝ → S}

theorem axis_bijective (onto : Function.Surjective a)
    (period : ∀ r t : ℝ, a r = a t ↔ ∃ n : ℤ, r = t + (n:ℝ)) :
    BijOn a (Ico 0 1) univ := by
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · intro r hr t ht he
    obtain ⟨n,hn⟩ := (period r t).mp he
    calc
      r = Int.fract r := (Int.fract_eq_self.mpr hr).symm
      _ = Int.fract t := by rw [hn, Int.fract_add_intCast]
      _ = t := Int.fract_eq_self.mpr ht
  · intro y _
    obtain ⟨r,rfl⟩ := onto y
    refine ⟨Int.fract r, ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,
      (period _ _).mpr ⟨-⌊r⌋, ?_⟩⟩
    simp [Int.fract, sub_eq_add_neg]

theorem strip_bijective (h : BijOn a (Ico 0 1) univ) :
    BijOn (cylinderMap a) strip univ := by
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · intro z hz w hw e
    exact Complex.ext (h.injOn hz hw (congrArg Prod.fst e)) (congrArg Prod.snd e)
  · rintro ⟨s,t⟩ _
    obtain ⟨r,hr,rfl⟩ := h.surjOn (mem_univ s)
    exact ⟨⟨r,t⟩,hr,rfl⟩

variable [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]

theorem strip_measure (ha : Continuous a) (ℓ : ℝ) (A : Set (S × ℝ))
    (hA : MeasurableSet A) :
    planeArea ℓ (strip ∩ (cylinderMap a ⁻¹' A)) = fermiArea (axisMeasure a) ℓ A := by
  have hm : Measurable (cylinderMap a) :=
    (ha.measurable.comp Complex.continuous_re.measurable).prodMk
      Complex.continuous_im.measurable
  have hf : Measurable (fun y : S × ℝ => ENNReal.ofReal
      (ℓ * R / (4*Real.pi) * weight y.2)) :=
    (measurable_const.mul (weight_cont.measurable.comp measurable_snd)).ennreal_ofReal
  rw [planeArea, fermiArea, withDensity_apply _ (strip_measurable.inter (hm hA)),
    withDensity_apply _ hA, ← cylinder_map_strip ha, setLIntegral_map hA hf hm,
    Measure.restrict_restrict (hm hA), inter_comm]
  rfl

#print axioms axis_bijective
#print axioms strip_bijective
#print axioms strip_measure
end
end Bolza.Tube
