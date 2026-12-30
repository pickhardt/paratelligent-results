import PeriodDisk

/-! The disc of radius √0.41 embeds about every point of Bolza.
The displacement invariant is expressed in terms of cosh of hyperbolic
distance to avoid a choice of inverse hyperbolic function. -/
namespace Bolza.PeriodDisk
open Real Set Metric
noncomputable section
set_option maxHeartbeats 1300000

def radius : ℝ := Real.sqrt 0.41
def patch := closedBall (0:ℂ) radius

theorem radius_pos : 0 < radius := by unfold radius; positivity
theorem radius_sq : radius ^ 2 = 0.41 := Real.sq_sqrt (by norm_num)
theorem radius_small : radius < 1 := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)).mpr (by norm_num)
theorem patch_small : patch ⊆ ball (0:ℂ) 1 := closedBall_subset_ball radius_small
theorem patch_measurable : MeasurableSet patch := measurableSet_closedBall

/-- Cosh of the Poincaré distance on the unit disc of curvature -1. -/
def coshDist (z w : ℂ) : ℝ :=
  1 + 2 * ‖z-w‖^2 / ((1-‖z‖^2)*(1-‖w‖^2))

variable {X : Type} (p : X → ℂ → X)

/-- Distinct lifts of the same point in any centered universal cover. -/
def displacements : Set ℝ := {d | ∃ (x : X) (z w : ℂ), z ∈ ball (0:ℂ) 1 ∧
  w ∈ ball (0:ℂ) 1 ∧ z ≠ w ∧ p x z = p x w ∧ d = coshDist z w}

/-- The classical systole identity in the universal disc model. -/
def BolzaSystole : Prop := ∃ ℓ : ℝ,
  Real.cosh (ℓ/2) = 1 + Real.sqrt 2 ∧ sInf (displacements p) = Real.cosh ℓ

private theorem bounded : BddBelow (displacements p) := by
  refine ⟨1,?_⟩
  rintro _ ⟨_,z,w,hz,hw,_,_,rfl⟩
  have a (y : ℂ) (hy : y ∈ ball (0:ℂ) 1) : 0 < 1-‖y‖^2 := by
    rw [mem_ball,dist_zero_right] at hy
    exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hy (by decide))
  exact le_add_of_nonneg_right
    (div_nonneg (by positivity) (mul_pos (a z hz) (a w hw)).le)

private theorem close {z w : ℂ} (hz : z ∈ patch) (hw : w ∈ patch) :
    coshDist z w ≤ 10.5 := by
  rw [patch,mem_closedBall,dist_zero_right] at hz hw
  have a : 0.59 ≤ 1-‖z‖^2 := by linarith [pow_le_pow_left₀ (norm_nonneg _) hz 2,radius_sq]
  have b : 0.59 ≤ 1-‖w‖^2 := by linarith [pow_le_pow_left₀ (norm_nonneg _) hw 2,radius_sq]
  have c : 0.59*0.59 ≤ (1-‖z‖^2)*(1-‖w‖^2) :=
    mul_le_mul a b (by norm_num) (le_trans (by norm_num) a)
  have d : ‖z-w‖ ≤ 2*radius := by linarith only [norm_sub_le z w,hz,hw]
  have e := pow_le_pow_left₀ (norm_nonneg _) d 2
  rw [coshDist,← le_sub_iff_add_le',div_le_iff₀ (lt_of_lt_of_le (by norm_num) c)]
  linarith only [e,c,radius_sq]

theorem BolzaSystole.embedded {p : X → ℂ → X} (sys : BolzaSystole p) (x : X) :
    InjOn (p x) patch := by
  obtain ⟨ℓ,hl,hd⟩ := sys
  have hc : Real.cosh ℓ = 2*(1+Real.sqrt 2)^2-1 := by
    calc
      _ = Real.cosh (2*(ℓ/2)) := congrArg Real.cosh (by ring)
      _ = _ := by rw [Real.cosh_two_mul,Real.sinh_sq,hl]; ring
  have big : 10.5 < Real.cosh ℓ := by
    rw [hc]
    have r : 1.4 < Real.sqrt 2 := by
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith
  intro z hz w hw e
  by_contra ne
  have a : coshDist z w ∈ displacements p :=
    ⟨x,z,w,patch_small hz,patch_small hw,ne,e,rfl⟩
  exact (close hz hw).not_lt (big.trans_le (hd ▸ csInf_le (bounded p) a))

#print axioms BolzaSystole.embedded
end
end Bolza.PeriodDisk
