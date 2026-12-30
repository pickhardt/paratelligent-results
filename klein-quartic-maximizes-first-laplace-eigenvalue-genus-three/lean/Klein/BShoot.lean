import BPhase

namespace Klein.Sys.Shooting
open Real Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

/-! Shoot between frequencies 1 and 3. -/
namespace Phase
variable {k j : ℝ} (p : Phase k)

theorem close (q : Phase j) :
    dist (p.f R) (q.f R) ≤ (exp R - 1) * dist k j := by
  have v := dist_le_of_approx_trajectories_ODE (lip k)
    (a:=0) (b:=R) (εf:=0) (εg:=dist k j) (δ:=0)
    (f':=fun t => speed k t (p.f t)) (g':=fun t => speed j t (q.f t))
    p.cont.continuousOn (fun x hx => (p.ode x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (fun _ _ => le_of_eq (dist_self _))
    q.cont.continuousOn (fun x hx => (q.ode x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by intro x _; simp only [speed,Real.dist_eq,sub_sub_sub_cancel_right,abs_sub_comm]; exact le_rfl)
    (by simp [p.start,q.start]) R (right_mem_Icc.mpr radius.1.le)
  simpa [gronwallBound_of_K_ne_0,mul_comm] using v

theorem window : (k - 1/2)*R ≤ p.f R ∧ p.f R ≤ (k + 1/2)*R := by
  have l : MonotoneOn (fun x => p.f x - (k-1/2)*x) (Icc (0:ℝ) R) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (p.cont.sub (continuous_const.mul continuous_id')).continuousOn
      (f' := fun t => speed k t (p.f t) - (k-1/2)*1)
      (fun t ht => ((p.ode t (interior_subset ht)).sub
        ((hasDerivAt_id' t).const_mul _)).hasDerivWithinAt)
      (fun t _ => by linarith [bound_speed k t (p.f t)])
  have u : MonotoneOn (fun x => (k+1/2)*x - p.f x) (Icc (0:ℝ) R) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      ((continuous_const.mul continuous_id').sub p.cont).continuousOn
      (f' := fun t => (k+1/2)*1 - speed k t (p.f t))
      (fun t ht => (((hasDerivAt_id' t).const_mul _).sub
        (p.ode t (interior_subset ht))).hasDerivWithinAt)
      (fun t _ => by linarith [bound_speed k t (p.f t)])
  have a := l (left_mem_Icc.mpr radius.1.le) (right_mem_Icc.mpr radius.1.le) radius.1.le
  have b := u (left_mem_Icc.mpr radius.1.le) (right_mem_Icc.mpr radius.1.le) radius.1.le
  simp only [p.start,mul_zero,sub_zero] at a b
  exact ⟨sub_nonneg.mp a, sub_nonneg.mp b⟩

theorem strict (hk : 1 ≤ k) : StrictMonoOn p.f (Icc (0:ℝ) R) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p.cont.continuousOn
  intro x hx
  rw [(p.ode x (interior_subset hx)).deriv]
  linarith [(bound_speed k x (p.f x)).1]
end Phase

theorem shoot : ∃ k : ℝ, 1 ≤ k ∧ ∃ p : Phase k, p.f R = π := by
  classical
  let p := fun k (h : k ∈ Icc (1:ℝ) 3) => Classical.choice (solve k h)
  let f := fun k => if h : k ∈ Icc (1:ℝ) 3 then (p k h).f R else 0
  have d (k) (h : k ∈ Icc (1:ℝ) 3) : f k = (p k h).f R := dif_pos h
  have lipF : LipschitzOnWith ⟨exp R - 1,sub_nonneg.mpr (one_le_exp_iff.mpr radius.1.le)⟩ f
      (Icc (1:ℝ) 3) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [d x hx,d y hy]
    exact (p x hx).close (p y hy)
  have b : π ∈ Icc (f 1) (f 3) := by
    have l := (p 1 (by norm_num)).window.2
    have u := (p 3 (by norm_num)).window.1
    rw [d 1 (by norm_num),d 3 (by norm_num)]
    unfold R at *
    constructor <;> linarith [pi_gt_three,pi_lt_four]
  obtain ⟨k,hk,e⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 3) lipF.continuousOn b
  exact ⟨k,hk.1,p k hk,(d k hk).symm.trans e⟩

#print axioms shoot

end
end Klein.Sys.Shooting

