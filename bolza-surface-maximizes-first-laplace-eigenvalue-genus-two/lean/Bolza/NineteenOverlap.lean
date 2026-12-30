import NineteenProjectRank
import NineteenNonzero
import EighteenModesMirror

/-! # The computed traces ensure overlap with the exact eigenspaces -/
namespace Bolza.Quasi
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000
attribute [local instance] Model.meas Model.finite Model.normed Model.ips
variable {lam : ℕ → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem Spectrum.Block.twice {b : Spectrum H} {A : H ≃ₗᵢ[ℝ] H} (h : b.Block lam A) :
    b.Block lam (A.trans A) := by
  intro i j neq
  have pull (z : H) : ⟪A.symm (b.fn i),z⟫_ℝ = ⟪b.fn i,A z⟫_ℝ := by
    rw [← A.inner_map_map (A.symm (b.fn i)) z,A.apply_symm_apply]
  have s := (b.complete (A (b.fn j))).mapL (innerSL ℝ (A.symm (b.fn i)))
  simp only [Function.comp_def,innerSL_apply,real_inner_smul_right,pull,map_smul,smul_eq_mul] at s
  have e : (fun k => ⟪b.fn k,A (b.fn j)⟫_ℝ * ⟪b.fn i,A (b.fn k)⟫_ℝ) =
      fun _ : ℕ => (0 : ℝ) := by
    funext k
    by_cases hk : withZero lam k = withZero lam j
    · rw [h i k (fun eq => neq (eq.trans hk)),mul_zero]
    rw [h k j hk,zero_mul]
  rw [e] at s
  exact s.unique hasSum_zero

theorem RawGram.total
    {d : ℕ} {p : Fin d → H} {N : ℝ} (g : RawGram p N) :
    (∑ i, ‖p i‖^2) = d*N^2 := by
  have h (i : Fin d) : ‖p i‖^2 = N^2 := by
    rw [← real_inner_self_eq_norm_sq,g i i,if_pos rfl]
  simp [h]

namespace Lens.Input
variable (v : Input (withZero lam))

theorem lowerT : 0.39 ≤ ‖v.T.p 0‖ := by
  have h := v.aT.scalar.total.symm.trans v.normT
  norm_num at h
  nlinarith only [h,Cub.I0.1,norm_nonneg (v.T.p 0)]

theorem lowerU : 0.20 ≤ ‖v.U.p 0‖ := by
  have h := v.aU.scalar.total.symm.trans v.normU
  norm_num at h
  nlinarith only [h,Cub.I2.1,norm_nonneg (v.U.p 0)]

theorem hitsT (s : Cluster lam) :
    ∃ i, ⟪v.model.j (v.model.basis.fn 1),v.T.p i⟫_ℝ ≠ 0 :=
  s.detectT v.symmetry.t.T v.aT.scalar v.lowerT 0 (by decide)

theorem hitsU (s : Cluster lam) :
    ∃ i, ⟪v.model.j (v.model.basis.fn 4),v.U.p i⟫_ℝ ≠ 0 :=
  s.detectU v.symmetry.t.U v.aU.scalar v.lowerU 3 (by decide) (by decide)

#print axioms hitsT
#print axioms hitsU
end Lens.Input
end
end Bolza.Quasi
