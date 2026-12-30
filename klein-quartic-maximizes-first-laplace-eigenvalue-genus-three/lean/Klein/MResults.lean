import MGlobal

/-! # Stability above the cutoff and a global gap outside every small ball

The equality case is included. In the global alternative the exclusion
of small lifts makes sense even for points outside the chart image. -/
namespace Klein.SpectralSurface
open MeasureTheory Stability
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 23000

variable {X M E S B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace S] [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace B]
    {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {eig : X → ℝ} {K x : X} {model : E → X}
    (a : Inputs M μ ν eig K model)
include a

theorem sharp {h : E} (ht : 0 < ‖h‖) (hu : ‖h‖ ≤ 0.065)
    (high : G ≤ eig (model h)) :
    ‖h‖ < 0.00000000182 ∧ 0.02633*‖h‖ < eig K - eig (model h) :=
  microscopic ht hu a.center.tight.2 high (local_drop a ht hu).1

theorem stability (high : G ≤ eig x) :
    ∃ h, model h = x ∧ ‖h‖ < 0.00000000182 ∧ (h = 0 ↔ x = K) ∧
      loss ‖h‖ ≤ eig K - eig x ∧ 0.02633*‖h‖ ≤ eig K - eig x := by
  obtain ⟨h,rfl,hu⟩ := locate a high
  by_cases z : h = 0
  · exact ⟨0,by rw [z],by norm_num,by simp [z,a.origin],
      by simp [z,a.origin,loss],by simp [z,a.origin]⟩
  have ht := norm_pos_iff.mpr z
  obtain ⟨r,q⟩ := sharp a ht hu high
  refine ⟨h,rfl,r,⟨fun f => (z f).elim,?_⟩,(local_drop a ht hu).1.le,q.le⟩
  intro hit
  rw [hit] at q
  linarith

theorem strict (hx : x ≠ K) : eig x < eig K := by
  rcases lt_or_ge (eig x) G with low|high
  · unfold G at low
    linarith only [low,a.center.tight.1]
  obtain ⟨h,_,_,eq,_,bound⟩ := stability a high
  have pos := norm_pos_iff.mpr (mt eq.mp hx)
  linarith only [bound,pos]

theorem maximizer (x : X) :
    eig x ≤ eig K ∧ (eig x = eig K ↔ x = K) := by
  by_cases h : x = K
  · simp [h]
  have f := strict a h
  exact ⟨f.le,iff_of_false f.ne h⟩

theorem near {ε : ℝ} (small : ε ≤ 0.00000000004785)
    (hx : eig K - eig x ≤ ε) :
    ∃ h, model h = x ∧ ‖h‖ < 0.00000000182 ∧ ‖h‖ ≤ ε / 0.02633 := by
  have high : G ≤ eig x := by unfold G; linarith only [small,hx,a.center.tight.1]
  obtain ⟨h,e,r,_,_,q⟩ := stability a high
  exact ⟨h,e,r,(le_div_iff₀ (by norm_num : (0:ℝ)<0.02633)).mpr (by linarith only [q,hx])⟩

/-- If x has no lift of norm strictly less than r, then there is a gap.
The claim includes points that do not have a lift of any norm. -/
theorem quantitative {r : ℝ} (outside : ∀ h, model h = x → r ≤ ‖h‖) :
    min 0.00000000004785 (0.02633*r) ≤ eig K - eig x := by
  rcases lt_or_ge (eig x) G with low|high
  · apply min_le_of_left_le
    unfold G at low
    linarith only [low,a.center.tight.1]
  obtain ⟨h,e,_,_,_,q⟩ := stability a high
  apply min_le_of_right_le
  linarith only [outside h e,q]

#print axioms maximizer
end
end Klein.SpectralSurface

