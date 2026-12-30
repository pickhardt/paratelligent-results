import FArea

/-! # The distribution of the volume coordinate -/
namespace Klein.Hexagonal.Tubes
open Set Real MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Klein.Sys
namespace Profile
variable {X : Type} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {ρ : X → ℝ} {K : ℝ} (h : Profile μ ρ K)

def q (h : Profile μ ρ K) (x : X) := h.transfer (ρ x) / R

variable [IsFiniteMeasure μ]

theorem q_range (x : X) : h.q x ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (h.positive _) radius_pos.le, (div_le_one radius_pos).mpr (h.upper _)⟩

theorem q_lip : LipschitzWith (⟨1/R,by have := radius_pos; positivity⟩ : ℝ≥0) h.q := by
  have c : LipschitzWith 1 (h.transfer ∘ ρ) := by simpa using h.contraction.comp h.short
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have le := c.dist_le_mul x y
  rw [NNReal.coe_one,one_mul,Function.comp_apply,Function.comp_apply,Real.dist_eq] at le
  change dist (h.transfer (ρ x) / R) (h.transfer (ρ y) / R) ≤ 1 / R * _
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos radius_pos,div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right le radius_pos.le

variable [CompactSpace X]

omit [IsFiniteMeasure μ] in
theorem saturated : ∃ D, 0 ≤ D ∧ (∀ x : X, ρ x ≤ D) ∧ h.transfer D = R := by
  obtain ⟨M,hM⟩ := (isCompact_range h.short.continuous).bddAbove
  let D := max 0 M
  have hu (x : X) : ρ x ≤ D := le_trans (hM ⟨x,rfl⟩) (le_max_right _ _)
  refine ⟨D,le_max_left _ _,hu,?_⟩
  apply sinh_injective
  apply mul_left_cancel₀ h.pos.ne'
  rw [h.recovers,area,show {x | ρ x ≤ D} = univ from eq_univ_of_forall hu,h.total]

/-- Take the last radius on each plateau to include the full sublevel set. -/
theorem distribution {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    μ.real {x | h.q x ≤ z} = K * sinh (R*z) := by
  obtain ⟨D,d,hu,endD⟩ := h.saturated
  have he : R*z ∈ Icc (h.transfer 0) (h.transfer D) := by
    rw [h.start,endD]
    exact ⟨mul_nonneg radius_pos.le hz.1,mul_le_of_le_one_right radius_pos.le hz.2⟩
  let S := Icc 0 D ∩ {s | h.transfer s = R*z}
  have sc : IsCompact S := isCompact_Icc.inter_right
    (isClosed_eq h.contraction.continuous continuous_const)
  obtain ⟨u,huu,eu⟩ := intermediate_value_Icc d h.contraction.continuous.continuousOn he
  obtain ⟨w,⟨_,ew⟩,last⟩ := sc.exists_isGreatest ⟨u,huu,eu⟩
  change h.transfer w = R*z at ew
  have eq : {x | h.q x ≤ z} = {x | ρ x ≤ w} := by
    ext x
    simp only [mem_setOf_eq,q,div_le_iff₀ radius_pos,mul_comm z,← ew]
    refine ⟨fun a => ?_,fun b => h.mono b⟩
    rcases le_total (ρ x) w with b|b
    · exact b
    · exact last ⟨⟨h.nonneg x,hu x⟩,(le_antisymm a (h.mono b)).trans ew⟩
  rw [eq,← ew,h.recovers]
  rfl

end Profile
#print axioms Profile.distribution
end
end Klein.Hexagonal.Tubes
