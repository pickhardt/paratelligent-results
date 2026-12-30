import GeoDiskRadius

/-! # Uniform embedded disks from the systole

A ten-term lower bound for exp(ℓ/2) suffices for both the usual
tanh criterion and a direct comparison of the displacement invariant
with the diameter of the closed disk. The latter also checks that
there are no identifications of points on its boundary. -/
namespace Bolza.Disk
open Real Set Metric PeriodDisk
noncomputable section
set_option maxHeartbeats 1800000

private theorem exp_half {ℓ : ℝ} (hle : 2.745426 < ℓ) :
    3.946 ≤ exp (ℓ/2) := by
  calc
    _ ≤ exp 1.372713 := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 10)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hle])

theorem tanh_bound {ℓ : ℝ} (hle : 2.745426 < ℓ) :
    0.3547 < (Real.tanh (ℓ/4))^2 := by
  have h : 3.946 ≤ exp (ℓ/4) * exp (ℓ/4) := by
    rw [← exp_add,show ℓ/4+ℓ/4 = ℓ/2 by ring]
    exact exp_half hle
  have a : 0.5956 ≤ Real.tanh (ℓ/4) := by
    rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos _), cosh_eq, sinh_eq, exp_neg]
    apply le_of_mul_le_mul_right _ (exp_pos (ℓ/4))
    have eq := inv_mul_cancel₀ (exp_pos (ℓ/4)).ne'
    linarith only [h, eq]
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) a 2)

private theorem cosh_bound {ℓ : ℝ} (hle : 2.745426 < ℓ) :
    7.815 < Real.cosh ℓ := by
  have a : 3.946^2 ≤ exp ℓ := by
    have h := pow_le_pow_left₀ (by norm_num) (exp_half hle) 2
    rwa [sq (exp _),← exp_add,show ℓ/2+ℓ/2 = ℓ by ring] at h
  rw [cosh_eq, exp_neg]
  apply lt_of_mul_lt_mul_right _ (exp_pos ℓ).le
  linarith only [a, inv_mul_cancel₀ (exp_pos ℓ).ne', sq_nonneg (exp ℓ - 3.946^2)]

private theorem bounded {X : Type} (p : X → ℂ → X) :
    BddBelow (PeriodDisk.displacements p) := by
  refine ⟨1,?_⟩
  rintro _ ⟨_,z,w,hz,hw,_,_,rfl⟩
  have h (y : ℂ) (hy : y ∈ ball (0:ℂ) 1) : 0 < 1-‖y‖^2 := by
    rw [mem_ball, dist_zero_right] at hy
    exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hy (by decide))
  exact le_add_of_nonneg_right
    (div_nonneg (by positivity) (mul_pos (h z hz) (h w hw)).le)

private theorem diameter {z w : ℂ}
    (hz : z ∈ closedBall (0:ℂ) (Real.sqrt 0.3547))
    (hw : w ∈ closedBall (0:ℂ) (Real.sqrt 0.3547)) :
    coshDist z w ≤ 7.815 := by
  rw [mem_closedBall,dist_zero_right] at hz hw
  have r := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.3547)
  have a : 0.6453 ≤ 1-‖z‖^2 := by linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2,r]
  have b : 0.6453 ≤ 1-‖w‖^2 := by linarith only [pow_le_pow_left₀ (norm_nonneg _) hw 2,r]
  have c : 0.6453*0.6453 ≤ (1-‖z‖^2)*(1-‖w‖^2) :=
    mul_le_mul a b (by norm_num) (le_trans (by norm_num) a)
  have d : ‖z-w‖ ≤ 2*Real.sqrt 0.3547 := by linarith only [norm_sub_le z w,hz,hw]
  have e := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [coshDist,← le_sub_iff_add_le',div_le_iff₀ (lt_of_lt_of_le (by norm_num) c)]
  linarith only [e,c,r]

theorem embedded {X : Type} {p : X → ℂ → X} {ℓ : ℝ}
    (sys : sInf (Bolza.PeriodDisk.displacements p) = Real.cosh ℓ)
    (hle : 2.745426 < ℓ) (x : X) :
    Set.InjOn (p x) (Metric.closedBall (0:ℂ) (Real.sqrt 0.3547)) := by
  have sub : closedBall (0:ℂ) (Real.sqrt 0.3547) ⊆ ball 0 1 :=
    closedBall_subset_ball ((Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by norm_num))
  intro z hz w hw e
  by_contra ne
  have a : coshDist z w ∈ displacements p := ⟨x,z,w,sub hz,sub hw,ne,e,rfl⟩
  have le := csInf_le (bounded p) a
  rw [sys] at le
  exact (diameter hz hw).not_lt ((cosh_bound hle).trans_le le)

#print axioms tanh_bound
#print axioms embedded
end
end Bolza.Disk
