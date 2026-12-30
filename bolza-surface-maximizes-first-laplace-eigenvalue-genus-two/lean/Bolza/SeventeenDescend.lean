import SeventeenStrip
import SeventeenGlue

/-! # Descent of the local plane area law

Lift an injective measurable subset of the band to its unique representatives
in the half-open strip. They lie in a compact rectangle on which the local
area laws glue. The upper edge in the axial coordinate is excluded only
when choosing representatives, so no assumption about its measure is needed.
-/
namespace Bolza.Tube
open Set MeasureTheory Topology
set_option maxHeartbeats 1600000

variable {X S : Type} [TopologicalSpace X] [MeasurableSpace X] [T2Space X] [BorelSpace X]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    {ν : Measure X} {ℓ : ℝ} {p : S × ℝ → X} {q : ℂ → X} {a : ℝ → S}

theorem quotient_area (ha : Continuous a) (hb : BijOn a (Ico 0 1) univ)
    (hq : Continuous q) (eq : ∀ z, p (cylinderMap a z) = q z)
    (law : ∀ w : ℂ, ∃ u ∈ 𝓝 w, ∀ A : Set ℂ, MeasurableSet A → A ⊆ u →
      InjOn q A → ν (q '' A) = planeArea ℓ A)
    (A : Set (S × ℝ)) (hA : MeasurableSet A) (sub : A ⊆ band S) (hi : InjOn p A) :
    ν (p '' A) = fermiArea (axisMeasure a) ℓ A := by
  let K := Complex.equivRealProdCLM.symm '' (Icc (0:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  let B := strip ∩ (cylinderMap a ⁻¹' A)
  have hm : Measurable (cylinderMap a) :=
    (ha.measurable.comp Complex.continuous_re.measurable).prodMk
      Complex.continuous_im.measurable
  have hB : MeasurableSet B := strip_measurable.inter (hm hA)
  have subB : B ⊆ K := by
    intro z hz
    refine ⟨Complex.equivRealProdCLM z, ?_, Complex.equivRealProdCLM.symm_apply_apply z⟩
    exact ⟨Ico_subset_Icc_self hz.1, (sub hz.2).2⟩
  have bij := strip_bijective hb
  have hiB : InjOn q B := by
    intro z hz w hw h
    exact bij.injOn hz.1 hw.1 (hi hz.2 hw.2 ((eq z).trans (h.trans (eq w).symm)))
  have image_eq : p '' A = q '' B := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨z,hz,rfl⟩ := bij.surjOn (mem_univ s)
      exact ⟨z,⟨hz,hs⟩,(eq z).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨cylinderMap a z,hz.2,eq z⟩
  rw [image_eq, patch_area hq law K hK B hB subB hiB]
  exact strip_measure ha ℓ A hA

#print axioms quotient_area
end Bolza.Tube
