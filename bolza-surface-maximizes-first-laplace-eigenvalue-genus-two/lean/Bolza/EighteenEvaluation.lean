import EighteenCircles
import EighteenMeanODE
import EighteenMeanRadial

/-! # Uniform evaluation bound on the normalized first triple -/
namespace Bolza.MassField.Circles
open MeasureTheory
noncomputable section
set_option maxHeartbeats 2200000
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {lam : ℝ}
    {φ : Fin 3 → C(X,ℝ)}

theorem disk (a : Circles μ φ lam) (hl : 0 < lam) (hu : lam ≤ 4) (x : X) :
    MassField.sq φ x ≤ 1/Real.pi := by
  let u (i : Fin 3) := φ i x
  let U := u 0^2 + u 1^2 + u 2^2
  have pos : 0 ≤ U := by unfold U; positivity
  have h : (lin φ u) x = U := by
    simp only [lin,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,U,u]
    ring
  have q : MassField.sq φ x = U/3 := by
    simp only [MassField.sq,ContinuousMap.add_apply,ContinuousMap.smul_apply,
      ContinuousMap.pow_apply,smul_eq_mul,U,u]
    ring
  rw [q]
  refine MeanRadial.bound (b := a.b) (q := fun r => ∫ z, ((lin φ u)^2) z ∂a.σ x r)
    pos (MeanODE.lower hl hu a.initial a.zero a.db a.dv a.cv) ?_
    (a.polar x ((lin φ u)^2)).1 (a.upper x u)
  intro r hr
  exact h ▸ a.meanSq x u r hr

#print axioms disk
end
end Bolza.MassField.Circles
