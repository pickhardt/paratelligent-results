import NineteenDistance
import NineteenOverlap
import NineteenLoss
import NineteenSample

/-! # Scalar samples of the deformation are normalized projections -/
namespace Bolza.Quasi.Lens.Input
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 15000
attribute [local instance] Model.meas Model.finite Model.normed Model.ips
variable {lam : ℕ → ℝ} (v : Input (withZero lam)) (c : Cluster lam)
    (eq : lam 1 = lam 0 ∧ lam 2 = lam 0)

def projected (i : Fin 3) : v.model.H :=
  let f := ‖v.T.f i‖⁻¹ • v.T.f i
  let p := firstP lam v.model.basis f
  ‖p‖⁻¹ • p

theorem raw_norm (i : Fin 3) : 0.39 ≤ ‖v.T.p i‖ := by
  have k := v.aT.scalar i i
  rw [if_pos rfl,real_inner_self_eq_norm_sq] at k
  exact v.lowerT.trans_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp k).symm

include c eq in
theorem projection_unit (i : Fin 3) : ‖v.projected i‖ = 1 :=
  (c.first_column eq v.symmetry.t.T v.aT.scalar v.lowerT i).2.2.2.1

include c in
theorem spectral (i : Fin 3) (k : ℕ) (ne : withZero lam k ≠ lam 0) :
    ⟪v.model.basis.fn k,v.projected i⟫_ℝ = 0 := by
  simp only [projected,real_inner_smul_right,c.first_coeff,if_neg ne,mul_zero]

def scalarSample (r : TrialIntegrals) (i : Fin 3) :
    First.Sample (Lp ℝ 2 v.model.μ) 1 (fixedLoss r).f := by
  have a := c.first_column eq v.symmetry.t.T v.aT.scalar v.lowerT i
  refine valueSample (fixedLoss_lower r) (v.T.p i) (v.model.j (v.T.f i))
    (v.model.j (v.projected i)) (v.raw_norm i) a.1 ?_ ?_
  · rw [v.model.j.norm_map]
    exact v.projection_unit c eq i
  · rw [v.model.j.norm_map,← map_smul,← map_sub,v.model.j.norm_map]
    exact a.2.2.2.2.1

#print axioms scalarSample
#print axioms spectral
end
end Bolza.Quasi.Lens.Input
