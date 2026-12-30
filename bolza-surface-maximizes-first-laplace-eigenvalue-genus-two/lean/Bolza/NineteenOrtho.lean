import NineteenScalar

/-! # Orthonormality of the normalized first eigenfunctions

A spectral projection commuting with both generators preserves the
symmetries of the glued triple. Its Gram matrix is scalar. Rescaling
each column before and after projection preserves the off-diagonal zeros. -/
namespace Bolza.Quasi
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 15000

theorem TAction.orthonormal_projected {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : Fin 3 → H} (a : TAction f) (P : H →ₗ[ℝ] H)
    (cA : ∀ u, P (a.A u) = a.A (P u)) (cB : ∀ u, P (a.B u) = a.B (P u))
    (unit : ∀ i, ‖‖P (‖f i‖⁻¹ • f i)‖⁻¹ • P (‖f i‖⁻¹ • f i)‖ = 1) :
    Orthonormal ℝ (fun i => ‖P (‖f i‖⁻¹ • f i)‖⁻¹ • P (‖f i‖⁻¹ • f i)) := by
  refine ⟨unit,?_⟩
  intro i j h
  have z : ⟪P (f i),P (f j)⟫_ℝ = 0 :=
    ((a.project P cA cB).scalar i j).trans (if_neg h)
  simp only [map_smul,real_inner_smul_left,real_inner_smul_right,z,mul_zero]

#print axioms TAction.orthonormal_projected

namespace Surface.Realization
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)
    (centered : Tube.Centered p) (iso : Isometric p q.orbit.mirrors)

theorem orthonormal (law : Mirrors.Law q.orbit.mirrors (q.trials.t.function q.res) Mirrors.T) :
    Orthonormal ℝ (fun i => (q.scalar centered iso i).field) := by
  have blocks (i : Fin 3) : q.res.b.Block q.res.lam (q.orbit.mirrors.pull i) :=
    q.res.block q.orbit.mirrors i (orthogonal_pull _ (iso i))
  let c := (q.cluster centered).some
  exact (Mirrors.tAction q.orbit.mirrors law).orthonormal_projected
    (firstP q.res.lam q.res.b)
    (c.commute q.res.b _ (blocks 1)) (c.commute q.res.b _ (blocks 2))
    (q.norm_one centered iso)

#print axioms orthonormal
end Surface.Realization
end
end Bolza.Quasi
