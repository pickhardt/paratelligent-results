import FTEscape

/-! # Continuation along a path avoiding the boundary image

Suppose the endpoint is missed. Form one vector field on the full
parameter space. On the first ball it is the endpoint difference.
On the next shell keep the evaluation point on the boundary and slide
the target back to the center. Then shrink the evaluation radius to a
scale where the derivative gives a deformation to a radial field.
The cubical intermediate value theorem forces a zero.
-/
namespace Klein.Cubical
open Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def cut (r : ℝ) : ℝ := min 1 (max 0 r)

private theorem cut_mem (r : ℝ) : cut r ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

private theorem cut_one {r : ℝ} (h : 1 ≤ r) : cut r = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

private theorem cut_nil {r : ℝ} (h : r ≤ 0) : cut r = 0 := by
  rw [cut,max_eq_left h,min_eq_right zero_le_one]

private theorem cut_cont : Continuous cut :=
  continuous_const.min (continuous_const.max continuous_id)

theorem carry [Fintype ι] [DecidableEq ι] (J : E ≃L[ℝ] (ι → ℝ))
    {R : ℝ} (hr : 0 < R) (F : E → E) (γ : ℝ → E)
    (cf : ContinuousOn F (closedBall 0 R)) (cg : ContinuousOn γ (Icc 0 1))
    (start : γ 0 = F 0)
    (one : ∀ x : E, ‖x‖ ≤ R → F x = F 0 → x = 0)
    (avoid : ∀ t ∈ Icc (0:ℝ) 1, ∀ x : E, ‖x‖ = R → F x ≠ γ t)
    (der : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0) :
    ∃ x : E, ‖x‖ < R ∧ F x = γ 1 := by
  obtain ⟨δ,dpos,dle,small⟩ := linear_scale hr der
  let rad : E → ℝ := fun x => max δ (min R (2*R+1 - ‖x‖))
  let q : E → ℝ := fun x => rad x / max R ‖x‖
  let z : E → E := fun x => q x • x
  let t : E → ℝ := fun x => cut (R+1 - ‖x‖)
  let w : E → ℝ := fun x => cut (‖x‖ - (2*R+1))
  have qpos (x : E) : 0 < q x := div_pos (lt_of_lt_of_le dpos (le_max_left _ _))
    (lt_of_lt_of_le hr (le_max_left _ _))
  have top (x : E) (hx : ‖x‖ ≤ R+1) : rad x = R := by
    unfold rad
    rw [min_eq_left (by linarith only [hx] : R ≤ 2*R+1 - ‖x‖),
      max_eq_right dle]
  have inner (x : E) (hx : ‖x‖ ≤ R) : z x = x := by
    unfold z q
    rw [top x (by linarith only [hx]),max_eq_left hx,div_self hr.ne',one_smul]
  have outer (x : E) (hx : R ≤ ‖x‖) : ‖z x‖ = rad x := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (qpos x).le]
    unfold q
    rw [max_eq_right hx,div_mul_cancel₀ _ (hr.trans_le hx).ne']
  have bounded (x : E) : ‖z x‖ ≤ R := by
    rcases le_total ‖x‖ R with h|h
    · rwa [inner x h]
    · rw [outer x h]
      exact max_le dle (min_le_left _ _)
  let u : E → E := fun x => F (z x) - γ (t x) + w x • (z x - (F (z x) - F 0))
  have cont : Continuous u := by
    have cr : Continuous rad :=
      continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
    have cq : Continuous q := cr.div (continuous_const.max continuous_norm)
      (fun _ => (lt_of_lt_of_le hr (le_max_left _ _)).ne')
    have cz : Continuous z := cq.smul continuous_id
    have ct : Continuous t := cut_cont.comp (continuous_const.sub continuous_norm)
    have cw : Continuous w := cut_cont.comp (continuous_norm.sub continuous_const)
    have crf := cf.comp_continuous cz (fun x => mem_closedBall.mpr
      (by rw [dist_zero_right];exact bounded x))
    have crg := cg.comp_continuous ct (fun x => cut_mem _)
    exact (crf.sub crg).add (cw.smul (cz.sub (crf.sub continuous_const)))
  obtain ⟨x,hx⟩ := outward_zero J u cont (2*R+2) (by linarith only [hr]) (by
    intro y hy
    refine ⟨q y,qpos y,?_⟩
    have te : t y = 0 := cut_nil (by linarith only [hr,hy])
    have we : w y = 1 := cut_one (by linarith only [hy])
    unfold u
    rw [te,start,we,one_smul,add_sub_cancel])

  unfold u at hx
  rcases le_total ‖x‖ (2*R+1) with h|h
  · have we : w x = 0 := cut_nil (sub_nonpos.mpr h)
    rw [we,zero_smul,add_zero,sub_eq_zero] at hx
    rcases lt_or_ge ‖x‖ R with a|a
    · have te : t x = 1 := cut_one (by linarith only [a])
      rw [inner x a.le,te] at hx
      exact ⟨x,a,hx⟩
    rcases le_total ‖x‖ (R+1) with b|b
    · exact (avoid _ (cut_mem _) (z x) ((outer x a).trans (top x b)) hx).elim
    have te : t x = 0 := cut_nil (sub_nonpos.mpr b)
    rw [te,start] at hx
    have ze := one _ (bounded x) hx
    have m := outer x a
    rw [ze,norm_zero] at m
    exact ((lt_of_lt_of_le dpos (le_max_left _ _)).ne m).elim
  · have te : t x = 0 := cut_nil (by linarith only [hr,h])
    rw [te,start] at hx
    have b : ‖z x‖ = δ := by
      rw [outer x (by linarith only [hr,h])]
      exact max_eq_left ((min_le_right _ _).trans ((sub_nonpos.mpr h).trans dpos.le))
    exact (small _ b (w x) (cut_mem _).1 (cut_mem _).2 hx).elim

#print axioms carry
end
end Klein.Cubical
