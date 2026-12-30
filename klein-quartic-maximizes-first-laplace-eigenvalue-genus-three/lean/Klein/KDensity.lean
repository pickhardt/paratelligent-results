import KDensityEstimate
import KDensityField
import KDensityReplay
namespace Klein.KDensity
noncomputable section

theorem deviation (z : Point) : |value z - 56| ≤ 1.489 := by
  have b := envelope_le value_ok
  have h := (field_bound 0 z).trans b
  norm_num [value,baseline] at h ⊢
  exact h

theorem valueBounds (z : Point) : 54.5 ≤ value z ∧ value z ≤ 57.5 := by
  obtain ⟨lo,hi⟩ := abs_le.mp (deviation z)
  constructor <;> linarith only [lo,hi]

theorem energyBounds (z : Point) : -184 ≤ energy z ∧ energy z ≤ 184 := by
  have u := abs_le.mp ((field_bound 1 z).trans (envelope_le plus_ok))
  have v := abs_le.mp ((field_bound (-1) z).trans (envelope_le minus_ok))
  norm_num [baseline] at u v
  unfold energy
  constructor <;> linarith only [u.1,u.2,v.1,v.2]

theorem Samples.massBounds {m : ℝ} (s : Samples m) :
    54.5*m ≤ s.eval value ∧ s.eval value ≤ 57.5*m :=
  s.compare valueBounds

theorem Samples.energyBound {m : ℝ} (s : Samples m) :
    s.eval energy ≤ 184*m := (s.compare energyBounds).2

/-- The two tile inequalities needed for the weighted Rayleigh comparison.
Both integrals use the same pushforward of the weight, of total mass t². -/
theorem Samples.weighted {t a b : ℝ} (s : Samples (t^2))
    (h : a^2 = s.eval value) (k : b^2 = s.eval energy) :
    a^2 ≤ 57.5*t^2 ∧ b^2 ≤ 184*t^2 := by
  rw [h,k]
  exact ⟨s.massBounds.2,s.energyBound⟩

#print axioms Samples.weighted
#print axioms Samples.massBounds
#print axioms Samples.energyBound
end
end Klein.KDensity
