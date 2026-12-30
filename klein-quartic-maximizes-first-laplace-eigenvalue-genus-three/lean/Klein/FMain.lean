import FLocate

/-! # Comparison and stability for a single metric space -/
namespace Klein.Hexagonal.Comparison
open Stability MetricComparison CellComparison KleinMap
open QuadraticComparison (Data)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 440000
set_option maxRecDepth 56000
variable {E Y K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace Y] [MetricSpace K]
attribute [local instance] CircuitComparison.Reference.normed CircuitComparison.Reference.inner
  SpectralSurface.Base.normed SpectralSurface.Base.inner
variable (a : Family E)

def Covered (u : Chart E) (Y : Type) [MetricSpace Y] :=
  G ≤ first Y → Traced u Y ∨ Unsigned Y ∨ Within u.P Y

theorem stability (c : Covered a.chart Y) (high : G ≤ first Y) :
    ∃ h : E, Nonempty (Glued (a.chart.P h) ≃ᵢ Y) ∧ ‖h‖ < 0.00000000182 ∧
      (h = 0 ↔ Nonempty (Y ≃ᵢ Glued reference)) ∧
      0.02633 * ‖h‖ ≤ first (Glued reference) - first Y := by
  have w : Within a.chart.P Y := by
    rcases c high with t|s|w
    · exact locate a t high
    · exact unsigned _ a.chart.center s high
    · exact w
  obtain ⟨h,hu,⟨e⟩⟩ := w
  by_cases eq : h = 0
  · subst h
    have i := e.symm
    rw [a.chart.center] at i
    exact ⟨0,⟨e⟩,by norm_num,iff_of_true rfl ⟨i⟩,by rw [first_eq i];simp⟩
  have ht := norm_pos_iff.mpr eq
  have q := high.trans_eq (first_eq e).symm
  have drop := local_drop ht (a.matchMetric h ht hu q)
  have top : first (Glued reference) < 2.67793290664788 := a.center.tight.2
  obtain ⟨r,d⟩ := microscopic ht hu top q drop.1
  rw [first_eq e] at d
  refine ⟨h,⟨e⟩,r,iff_of_false eq ?_,d.le⟩
  rintro ⟨i⟩
  linarith only [first_eq i,ht,d]

theorem strict (c : Covered a.chart Y) (ne : ¬Nonempty (Y ≃ᵢ Glued reference)) :
    first Y < first (Glued reference) := by
  rcases lt_or_ge (first Y) G with low|high
  · exact low.trans a.above
  obtain ⟨h,_,_,z,b⟩ := stability a c high
  have pos := norm_pos_iff.mpr (mt z.mp ne)
  linarith only [pos,b]

theorem maximum (k : KleinPresentation K) (c : Covered a.chart Y) :
    first Y ≤ first K ∧ (first Y = first K ↔ Nonempty (Y ≃ᵢ K)) := by
  by_cases eq : Nonempty (Y ≃ᵢ K)
  · have v := first_eq (Classical.choice eq)
    exact ⟨v.le,iff_of_true v eq⟩
  obtain ⟨i⟩ := k.isometry
  have v := strict a c (fun ⟨j⟩ => eq ⟨j.trans i.symm⟩)
  rw [first_eq i]
  exact ⟨v.le,iff_of_false v.ne eq⟩

theorem near (k : KleinPresentation K) (c : Covered a.chart Y)
    {ε : ℝ} (small : ε ≤ 0.00000000004785) (gap : first K - first Y ≤ ε) :
    ∃ h : E, Nonempty (Glued (a.chart.P h) ≃ᵢ Y) ∧ ‖h‖ < 0.00000000182 ∧
      ‖h‖ ≤ ε / 0.02633 := by
  have lower : 2.67793290664785 < first K := by rw [k.value]; exact a.center.tight.1
  have high : G ≤ first Y := by unfold G; linarith only [gap,lower,small]
  obtain ⟨h,e,r,_,b⟩ := stability a c high
  obtain ⟨i⟩ := k.isometry
  rw [first_eq i] at gap
  exact ⟨h,e,r,(le_div_iff₀ (by norm_num : (0:ℝ)<0.02633)).mpr (by linarith only [b,gap])⟩

theorem quantitative (k : KleinPresentation K) (c : Covered a.chart Y) {r : ℝ}
    (out : ∀ h : E, Nonempty (Glued (a.chart.P h) ≃ᵢ Y) → r ≤ ‖h‖) :
    min 0.00000000004785 (0.02633*r) ≤ first K - first Y := by
  rcases le_total 0.00000000004785 (first K - first Y) with l|s
  · exact min_le_of_left_le l
  obtain ⟨h,e,_,u⟩ := near a k c s le_rfl
  exact min_le_of_right_le (by linarith only [
    (le_div_iff₀ (by norm_num : (0:ℝ) < 0.02633)).mp ((out h e).trans u)])

#print axioms maximum
#print axioms quantitative
#print axioms near
end
end Klein.Hexagonal.Comparison
