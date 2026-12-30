import NextOctagon
import NextTraceBase
import TwentyMinimum

/-! # The least displacement of the octagon quotient

Every change of center preserves the two-point distance. It therefore
suffices to bound collisions in the marked chart alone. The opposite-side
translation at the origin realizes the candidate lower bound.
-/
namespace Bolza.Quasi.Mirrors.Oct
open Metric PeriodDisk
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

private theorem defect_pos {z : ℂ} (h : z ∈ ball (0:ℂ) 1) : 0 < 1-‖z‖^2 := by
  rw [mem_ball,dist_zero_right] at h
  exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) h (by decide))

theorem shift_isometry {b r z w : ℂ} (hb : b ∈ ball (0:ℂ) 1) (hr : ‖r‖ = 1)
    (hz : z ∈ ball (0:ℂ) 1) (hw : w ∈ ball (0:ℂ) 1) :
    coshDist (Tube.shift b r z) (Tube.shift b r w) = coshDist z w := by
  have a := Tube.shift_denom hb hz
  have c := Tube.shift_denom hb hw
  have d : Tube.shift b r z - Tube.shift b r w =
      r * (((1-‖b‖^2 : ℝ) : ℂ)*(z-w) / ((1-star b*z)*(1-star b*w))) := by
    rw [Tube.shift,Tube.shift,← mul_sub,div_sub_div _ _ a c,
      Complex.ofReal_sub,Complex.ofReal_one,← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self,Complex.star_def]
    ring
  have nb := (defect_pos hb).ne'
  have nz := (defect_pos hz).ne'
  have nw := (defect_pos hw).ne'
  have az := norm_ne_zero_iff.mpr a
  have cw := norm_ne_zero_iff.mpr c
  rw [coshDist,coshDist,d,Tube.shift_defect hb hr hz,Tube.shift_defect hb hr hw,
    norm_mul,hr,one_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (defect_pos hb),norm_mul]
  simp only [Complex.star_def] at az cw ⊢
  field_simp
  ring

private theorem offset_sq : axialOffset^2 = 2*(root-1) := by
  have a : Triangle.a^2 = root-1 := Real.sq_sqrt Triangle.b_bounds.1.le
  have h : root^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [axialOffset,div_pow,mul_pow,a,show 1+(root-1) = root by ring,h]
  ring

theorem axis_distance : coshDist (move 0 0) 0 = 2*(1+root)^2-1 := by
  have h : root^2 = 2 := Real.sq_sqrt (by norm_num)
  have a : move 0 0 = (axialOffset : ℂ) := by simp [move_zero,axial]
  have small := move_small 0 (z:=0) (by norm_num)
  rw [a] at small
  have pos : 0 < 1-axialOffset^2 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) small (by decide : 2 ≠ 0))
  rw [coshDist,a,sub_zero,norm_zero,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  norm_num
  rw [← eq_sub_iff_add_eq',div_eq_iff pos.ne',offset_sq]
  linear_combination (4*root + 2) * h

private theorem length_witness : ∃ ℓ : ℝ,
    Real.cosh (ℓ/2) = 1 + root ∧ Real.cosh ℓ = 2*(1+root)^2-1 := by
  let a := 1+root
  let b := Real.sqrt (a^2-1)
  have h : 1 ≤ a := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have k : b^2 = a^2-1 := Real.sq_sqrt (by nlinarith)
  have pos : 0 < a+b := add_pos_of_pos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
  have e : (a+b)⁻¹ = a-b := inv_eq_of_mul_eq_one_right (by nlinarith)
  have d : Real.cosh (Real.log (a+b)) = 1+root := by
    rw [Real.cosh_log pos,e]
    change _ = a
    ring
  refine ⟨2 * Real.log (a+b),by rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)],?_⟩
  rw [Real.cosh_two_mul,Real.sinh_sq,d]
  ring

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} {o : X}

theorem systole (centered : Tube.Centered p) (h : Octagon (p o))
    (lower : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → z ≠ w → p o z = p o w →
      2*(1+root)^2-1 ≤ coshDist z w) : BolzaSystole p := by
  obtain ⟨ℓ,half,whole⟩ := length_witness
  refine ⟨ℓ,half,?_⟩
  rw [whole]
  apply IsLeast.csInf_eq
  constructor
  · have hz : ‖(0:ℂ)‖ < 1 := by norm_num
    have hw := move_small 0 hz
    have e : p o (move 0 0) = p o 0 := (h _ _ hw hz).mpr (.rel _ _ ⟨0,hz,rfl⟩)
    have ne : move 0 0 ≠ 0 := by
      intro a
      have b := axis_distance
      rw [a] at b
      norm_num [coshDist] at b
      have k : 0 < root := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    exact ⟨o,move 0 0,0,by rwa [mem_ball,dist_zero_right],mem_ball_self one_pos,ne,e,
      axis_distance.symm⟩
  · rintro _ ⟨x,z,w,hz,hw,ne,eq,rfl⟩
    obtain ⟨b,bound,ob⟩ := onto_center centered o x
    have hb : b ∈ ball (0:ℂ) 1 := by rwa [mem_ball,dist_zero_right]
    obtain ⟨r,hr,m⟩ := centered.move o b hb
    rw [ob] at m
    have act : ∀ u ∈ ball (0:ℂ) 1, p x (Tube.shift b r u) = p o u := m
    obtain ⟨u,hu,rfl⟩ := (Tube.shift_bij hb hr).surjOn hz
    obtain ⟨v,hv,rfl⟩ := (Tube.shift_bij hb hr).surjOn hw
    rw [act u hu,act v hv] at eq
    rw [shift_isometry hb hr hu hv]
    exact lower u v (by simpa only [mem_ball,dist_zero_right] using hu)
      (by simpa only [mem_ball,dist_zero_right] using hv)
      (fun e => ne (congrArg _ e)) eq

#print axioms shift_isometry
#print axioms axis_distance
#print axioms systole
end
end Bolza.Quasi.Mirrors.Oct
