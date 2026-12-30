import CSSmooth
import CSLipschitz
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A first-order metric test without preferred geodesic coordinates. -/
namespace Klein.Hexagonal.Stretch
open Set Metric MeasureTheory Filter Topology Asymptotics
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 38000

variable {X : Type} [MetricSpace X] {φ : ℂ → X} {f : X → ℝ}

def Tangent (φ : ℂ → X) : Prop :=
  ∀ k : ℝ≥0, 1 < (k:ℝ) → ∃ V ∈ 𝓝 (0:ℂ), LipschitzOnWith k φ V ∧
    ∀ a ∈ V, ∀ b ∈ V, dist a b ≤ k * dist (φ a) (φ b)

def Around (φ : ℂ → X) : Prop :=
  ∀ V ∈ 𝓝 (0:ℂ), φ '' V ∈ 𝓝 (φ 0)

theorem local_lip (h : Tangent φ) (o : Around φ)
    (d : ContDiffAt ℝ 1 (f ∘ φ) 0) :
    ∃ (K : ℝ≥0) (U : Set X), U ∈ 𝓝 (φ 0) ∧ LipschitzOnWith K f U := by
  obtain ⟨V,hV,_,u⟩ := h 2 (by norm_num)
  obtain ⟨K,W,hW,l⟩ := d.exists_lipschitzOnWith
  refine ⟨K * 2,φ '' (V ∩ W),o _ (inter_mem hV hW),?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [NNReal.coe_mul,mul_assoc]
  exact (l.dist_le_mul _ hx.2 _ hy.2).trans
    (mul_le_mul_of_nonneg_left (u _ hx.1 _ hy.1) K.coe_nonneg)

private theorem shrink {a b : ℝ} (h : ∀ k : ℝ≥0, 1 < (k:ℝ) → a ≤ b * k) : a ≤ b := by
  have e : ∀ᶠ x : ℝ in 𝓝[>] 1, a ≤ b * x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact h ⟨x,zero_le_one.trans (le_of_lt hx)⟩ hx
  have t : Tendsto (fun x : ℝ => b*x) (𝓝[>] 1) (𝓝 (b*1)) :=
    (continuous_const.mul continuous_id).continuousWithinAt
  simpa using le_of_tendsto_of_tendsto tendsto_const_nhds t e

theorem exact_slope (h : Tangent φ) (o : Around φ)
    {D : ℂ →L[ℝ] ℝ} (d : HasFDerivAt (f ∘ φ) D 0) :
    slope f (φ 0) = ‖D‖ := by
  have aux (ε : ℝ) (p : 0 < ε) (k : ℝ≥0) (l : 1 < (k:ℝ)) :
      (‖D‖ + ε) * k ∈ bounds f (φ 0) := by
    have est := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp d) p
    obtain ⟨V,hV,_,u⟩ := h k l
    obtain ⟨r,hr,t⟩ := Metric.mem_nhds_iff.mp (o _ (inter_mem hV est))
    refine ⟨by positivity,r,hr,?_⟩
    intro y hy
    obtain ⟨z,⟨hz,e⟩,rfl⟩ := t (mem_ball.mpr ((dist_comm _ _).trans_lt hy))
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (u 0 (mem_of_mem_nhds hV) z hz)
      (by positivity : 0 ≤ ‖D‖ + ε))
    simp only [zero_add,Function.comp_apply] at e
    rw [dist_zero_left,dist_comm,dist_eq_norm,add_mul]
    calc
      _ ≤ ‖D z‖ + ‖f (φ z) - f (φ 0) - D z‖ := by
        rw [norm_sub_rev (f (φ z) - f (φ 0))]
        exact norm_le_insert _ _
      _ ≤ _ := add_le_add (D.le_opNorm _) e
  apply le_antisymm
  · exact le_of_forall_pos_le_add fun ε p => shrink fun k hk =>
      csInf_le (bounds_below f (φ 0)) (aux ε p k hk)
  · refine le_csInf ⟨_,aux 1 one_pos 2 (by norm_num)⟩ ?_
    rintro b ⟨hb,r,hr,e⟩
    apply shrink
    intro k hk
    obtain ⟨V,hV,v,_⟩ := h k hk
    apply d.le_of_lip' (mul_nonneg hb k.coe_nonneg)
    filter_upwards [hV,(v.continuousOn.continuousAt hV) (ball_mem_nhds (φ 0) hr)] with z hz t
    change dist (φ z) (φ 0) < r at t
    rw [Function.comp_apply,Function.comp_apply,sub_zero,← dist_eq_norm,dist_comm,mul_assoc]
    apply (e _ ((dist_comm _ _).trans_lt t)).trans
    exact mul_le_mul_of_nonneg_left (by simpa using v.dist_le_mul 0 (mem_of_mem_nhds hV) z hz) hb

#print axioms exact_slope
end
end Klein.Hexagonal.Stretch
