import NineteenJetCenter
import TwentyLocal

/-! # Inverse branches in scaled coordinates

A local isometry acts orthogonally after recentering. Inverting this action
and then undoing the disk shift produces a branch through the prescribed
lift. Both choices of orientation give the same metric normalization. -/
namespace Bolza.Quasi.Mirrors
open Filter Topology Metric Lens
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500

private theorem orthogonal (A : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ((∀ w, A w = u*w) ∨ (∀ w, A w = u*star w)) := by
  have hu : ‖A 1‖ = 1 := by rw [A.norm_map,norm_one]
  let R := rotate (A 1) hu
  let B := A.trans R.symm
  have e : B 1 = 1 := by
    change R.symm (A 1) = 1
    rw [← show R 1 = A 1 from mul_one _,R.symm_apply_apply]
  have h : (B Complex.I).re = 0 := by
    have k := B.inner_map_map (1:ℂ) Complex.I
    rw [e] at k
    simpa [Complex.inner] using k
  have t : (B Complex.I).im ^ 2 = 1 := by
    have k : ‖B Complex.I‖^2 = 1 := by rw [B.norm_map,Complex.norm_I,one_pow]
    rw [Complex.sq_norm,Complex.normSq_apply,h,zero_mul,zero_add] at k
    exact (pow_two _).trans k
  have b (w : ℂ) : B w = (w.re:ℂ) + (w.im:ℂ) * B Complex.I := by
    have k : w.re • (1:ℂ) + w.im • Complex.I = w := by
      simp [Complex.real_smul,Complex.re_add_im]
    have j := (congrArg B k).symm
    rw [map_add,map_smul,map_smul,e,Complex.real_smul,Complex.real_smul,mul_one] at j
    exact j
  have a (w : ℂ) : A w = A 1 * B w := (R.apply_symm_apply (A w)).symm
  refine ⟨A 1,hu,?_⟩
  rcases sq_eq_one_iff.mp t with pos|neg
  · left
    have i : B Complex.I = Complex.I := Complex.ext h pos
    intro w
    rw [a w,b,i,Complex.re_add_im]
  · right
    have i : B Complex.I = -Complex.I := by apply Complex.ext <;> simp [h,neg]
    intro w
    rw [a w,b,i]
    congr 1
    apply Complex.ext <;> simp [Complex.star_def]

private def back (z : ℂ) (B : ℂ ≃ₗᵢ[ℝ] ℂ) (w : ℂ) : ℂ :=
  (B w/2+z)/(star z*(B w/2)+1)

private theorem back_map (z : ℂ) (B : ℂ ≃ₗᵢ[ℝ] ℂ) : Nonempty (DiskMap (back z B) z) := by
  obtain ⟨u,hu,h|h⟩ := orthogonal B
  · have e : back z B = DiskMap.turn z u := by
      funext w
      rw [back,h,DiskMap.turn]
      ring
    rw [e]
    exact ⟨DiskMap.centered z u hu⟩
  · have e : back z B = (fun w => star (DiskMap.turn (star z) (star u) w)) := by
      funext w
      simp only [back,h,DiskMap.turn,star_div₀,star_add,star_mul,star_one,star_star,
        star_ofNat]
      ring
    have d := (DiskMap.centered (star z) (star u) (by rwa [norm_star])).reflected
    rw [star_star] at d
    rw [e]
    exact ⟨d⟩

private theorem back_shift (z : ℂ) (B : ℂ ≃ₗᵢ[ℝ] ℂ) (hz : ‖z‖ < 1) :
    ∀ᶠ w in 𝓝 (0:ℂ), (back z B w-z)/(1-star z*back z B w) = B w/2 := by
  have e : ContinuousAt (fun w => star z*(B w/2)+1) (0:ℂ) := by fun_prop
  have c : ContinuousAt (back z B) 0 := by
    exact ContinuousAt.div (by fun_prop) e (by simp)
  have d : ContinuousAt (fun w => 1-star z*back z B w) (0:ℂ) :=
    continuousAt_const.sub (continuousAt_const.mul c)
  have dne : 1-star z*back z B 0 ≠ 0 := by
    simp only [back,map_zero,zero_div,zero_add,mul_zero,div_one]
    apply sub_ne_zero.mpr
    intro eq
    have k : ‖star z*z‖ < 1 := by
      rw [norm_mul,norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg z) hz.le).trans_lt hz
    rw [← eq,norm_one] at k
    exact lt_irrefl _ k
  filter_upwards [e.eventually_ne (by simp : star z*(B 0/2)+1 ≠ 0),
    d.eventually_ne dne] with w he hd
  have algebra (x : ℂ) (nonzero : star z*x+1 ≠ 0) :
      (x+z)/(star z*x+1)-z = x*(1-star z*((x+z)/(star z*x+1))) := by
    linear_combination div_mul_cancel₀ (x+z) nonzero
  rw [div_eq_iff hd,back]
  exact algebra _ he

theorem LocalAction.inverse_germ {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    {g : X → X} (a : LocalAction p g) (centered : Tube.Centered p) (o : X)
    (z : ℂ) (hz : ‖z‖^2 < 0.41) :
    ∃ Z : ℂ → ℂ, Nonempty (Lens.DiskMap Z z) ∧ ∀ᶠ w in 𝓝 (0:ℂ),
      g (p o (Z w)) = Tube.scaled p (g (p o z)) w ∧ ‖Z w‖^2 < 0.41 := by
  have small {u : ℂ} (h : ‖u‖^2 < 0.41) : ‖u‖ < 1 := by nlinarith
  have mz : z ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; exact small hz
  obtain ⟨r,hr,move⟩ := centered.move o z mz
  obtain ⟨A,sc⟩ := a.scaled (p o z)
  let B := A.symm.trans (rotate r hr).symm
  have cancel (w : ℂ) : r * B w = A.symm w := (rotate r hr).apply_symm_apply (A.symm w)
  obtain ⟨d⟩ := back_map z B
  refine ⟨back z B,⟨d⟩,?_⟩
  have rad : ∀ᶠ w in 𝓝 (0:ℂ), ‖back z B w‖^2 < 0.41 :=
    d.radial.1.continuousAt (gt_mem_nhds (by rw [d.center]; exact hz))
  have inv : Tendsto A.symm (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using A.symm.continuous.tendsto 0
  filter_upwards [rad,back_shift z B (small hz),inv.eventually sc] with w hw shift act
  refine ⟨?_,hw⟩
  have mw : back z B w ∈ ball (0:ℂ) 1 := by rw [mem_ball,dist_zero_right]; exact small hw
  rw [← move _ mw,shift,← mul_div_assoc,cancel]
  exact act.trans (congrArg (Tube.scaled p (g (p o z))) (A.apply_symm_apply w))

#print axioms LocalAction.inverse_germ
end
end Bolza.Quasi.Mirrors
