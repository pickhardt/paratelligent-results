import FTMiranda
import Mathlib.Tactic.Module

/-! An outward field must vanish. At a small scale the derivative
condition gives a straight-line deformation avoiding zero. -/

namespace Klein.Cubical
open Metric Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem outward_zero [Fintype ι] [DecidableEq ι] (J : E ≃L[ℝ] (ι → ℝ))
    (u : E → E) (hc : Continuous u) (R : ℝ) (hr : 0 < R)
    (out : ∀ x : E, R ≤ ‖x‖ → ∃ t : ℝ, 0 < t ∧ u x = t • x) :
    ∃ x, u x = 0 := by
  let B : ℝ := ‖(J : E →L[ℝ] (ι → ℝ))‖ * R + 1
  have hb : 0 < B := by unfold B;positivity
  let F : (ι → ℝ) → ι → ℝ := fun y => J (u (J.symm y))
  have cont : Continuous F := J.continuous.comp (hc.comp J.symm.continuous)
  have scale (y : ι → ℝ) (i : ι) (edge : ‖y i‖ = B) :
      ∃ t : ℝ, 0 < t ∧ F y i = t * y i := by
    have large : R ≤ ‖J.symm y‖ := by
      by_contra! small
      have m := (J : E →L[ℝ] (ι → ℝ)).le_opNorm (J.symm y)
      rw [ContinuousLinearEquiv.coe_coe,J.apply_symm_apply] at m
      have c := mul_le_mul_of_nonneg_left small.le (norm_nonneg (J : E →L[ℝ] (ι → ℝ)))
      have bad := ((norm_le_pi_norm y i).trans m).trans c
      unfold B at edge
      linarith only [bad,edge]
    obtain ⟨t,ht,et⟩ := out _ large
    refine ⟨t,ht,?_⟩
    rw [show F y i = J (u (J.symm y)) i by rfl,et,map_smul,J.apply_symm_apply]
    rfl
  obtain ⟨y,_,hy⟩ := miranda hb F cont.continuousOn (by
    intro v _ i
    constructor
    · intro h
      obtain ⟨t,p,e⟩ := scale v i (by rw [h,norm_neg,Real.norm_of_nonneg hb.le])
      rw [e,h]
      exact mul_neg_of_pos_of_neg p (neg_lt_zero.mpr hb)
    · intro h
      obtain ⟨t,p,e⟩ := scale v i (by rw [h,Real.norm_of_nonneg hb.le])
      rw [e,h]
      exact (mul_pos p hb).le)
  exact ⟨J.symm y,J.injective (hy.trans (map_zero J).symm)⟩

theorem linear_scale {F : E → E} {R : ℝ} (hr : 0 < R)
    (h : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧
      ∀ z : E, ‖z‖ = δ → ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
        F z - F 0 + w • (z - (F z - F 0)) ≠ 0 := by
  have b := (hasFDerivAt_iff_isLittleO_nhds_zero.mp h).def (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨s,hs,c⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp b
  refine ⟨min R s,lt_min hr hs,min_le_left _ _,?_⟩
  intro z hz w hw h1 eq
  have mem : z ∈ closedBall (0:E) s := by
    rw [mem_closedBall,dist_zero_right,hz]
    exact min_le_right _ _
  have e := c mem
  simp only [zero_add,ContinuousLinearMap.id_apply] at e
  have p : (1-w) • (F z - F 0 - z) = -z := by
    rw [show (1-w) • (F z - F 0 - z) =
        (F z - F 0 + w • (z - (F z - F 0))) - z by module,eq,zero_sub]
  have m := congrArg norm p
  rw [norm_smul,norm_neg,Real.norm_of_nonneg (sub_nonneg.mpr h1)] at m
  have q := mul_le_of_le_one_left (norm_nonneg (F z - F 0 - z)) (sub_le_self 1 hw)
  linarith only [m,q,e,hz,lt_min hr hs]

#print axioms outward_zero
#print axioms linear_scale
end
end Klein.Cubical
