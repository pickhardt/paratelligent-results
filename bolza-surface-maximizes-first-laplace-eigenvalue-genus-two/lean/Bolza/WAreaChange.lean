import WCenterPhase
import GeoDiskRadius

/-! # A consistent frame under two changes of center

Two maps into a centered disk that give the same point on the surface
and vanish at the same parameter agree locally by embeddedness. Their
complex derivatives determine the relative phase of the two charts. -/
namespace Bolza.Quasi.QCenter
open MeasureTheory Filter Topology Metric Tube
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

private theorem centered_deriv {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (r : ℂ) :
    HasDerivAt (shift z r) (r / ((1-‖z‖^2:ℝ) : ℂ)) z := by
  have k := shift_denom hz hz
  have a := hasDerivAt_id' z
  have h := (((a.sub_const z).div
    ((a.const_mul (star z)).const_sub 1) k).const_mul r)
  convert h using 1
  rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_pow,← Complex.conj_mul']
  change r / (1 - star z * z) = _
  simp only [Complex.star_def] at k ⊢
  field_simp
  ring

variable {X : Type} {p : X → ℂ → X} {D : ℂ → X} {r : ℂ → ℂ}

/-- The disk D has the orientation of the centered charts. -/
def Positioned (p : X → ℂ → X) (D : ℂ → X) (r : ℂ → ℂ) : Prop :=
  ∀ b ∈ ball (0:ℂ) 1, ‖r b‖ = 1 ∧
    ∀ w ∈ ball (0:ℂ) 1, p (D b) (shift b (r b) w) = D w

private theorem unit_of_primary {b : ℂ} (hb : ‖b‖^2 ≤ 0.17) : b ∈ ball (0:ℂ) 1 := by
  rw [mem_ball,dist_zero_right]
  nlinarith only [hb]

theorem Positioned.location (h : Positioned p D r) {b z : ℂ}
    (hb : ‖b‖^2 ≤ 0.17) (hz : z ∈ closedBall (0:ℂ) diskRadius) :
    p (D b) z = D (back b (r b) z) := by
  obtain ⟨hr,move⟩ := h b (unit_of_primary hb)
  have a := move _ (back_ball hb hr (small_ball hz))
  rwa [shift_back hb hr hz] at a

private theorem solved (u s d : ℂ) (v : ℝ) (hd : ‖d‖ ≠ 0) (hv : 0 < v)
    (eq : u / (((v*‖d‖):ℝ):ℂ) * d = s / (v:ℂ)) :
    u = s * (star d / (‖d‖:ℂ)) := by
  have c := Complex.ofReal_ne_zero.mpr hd
  have a := Complex.ofReal_ne_zero.mpr hv.ne'
  have m : d * star d = (‖d‖:ℂ)^2 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  rw [Complex.ofReal_mul] at eq
  have f : u * d = s * (‖d‖:ℂ) := by
    field_simp at eq
    apply mul_right_cancel₀ a
    linear_combination eq
  apply mul_right_cancel₀ (norm_ne_zero_iff.mp hd)
  rw [f,mul_assoc,div_mul_eq_mul_div,mul_comm (star _),m,pow_two,mul_div_cancel_right₀ _ c]

theorem Positioned.change (h : Positioned p D r) (sys : PeriodDisk.BolzaSystole p)
    {b z s : ℂ} (hb : ‖b‖^2 ≤ 0.17) (hz : z ∈ ball (0:ℂ) diskRadius)
    (move : ∀ y ∈ ball (0:ℂ) 1, p (p (D b) z) (shift z s y) = p (D b) y) :
    r (back b (r b) z) = s * phase b (r b) z := by
  let B := back b (r b)
  let w := B z
  have hr := (h b (unit_of_primary hb)).1
  have z₁ := small_ball (ball_subset_closedBall hz)
  have w₁ := back_ball hb hr z₁
  have derivative := (back_analytic hb hr _ z₁).differentiableAt.hasDerivAt
  have left := (centered_deriv w₁ (r w)).comp z derivative
  have right := centered_deriv z₁ s
  have germ : shift w (r w) ∘ B =ᶠ[𝓝 z] shift z s := by
    have patch : PeriodDisk.patch ∈ 𝓝 (0:ℂ) := closedBall_mem_nhds _ PeriodDisk.radius_pos
    have lp : ∀ᶠ x in 𝓝 z, shift w (r w) (B x) ∈ PeriodDisk.patch :=
      left.continuousAt.preimage_mem_nhds (by rw [Function.comp_apply,shift_zero]; exact patch)
    have rp : ∀ᶠ x in 𝓝 z, shift z s x ∈ PeriodDisk.patch :=
      right.continuousAt.preimage_mem_nhds (by rwa [shift_zero])
    filter_upwards [lp,rp,isOpen_ball.mem_nhds hz] with x l r' u
    apply sys.embedded (p (D b) z) l r'
    rw [move _ (small_ball (ball_subset_closedBall u)),
      h.location hb (ball_subset_closedBall hz),h.location hb (ball_subset_closedBall u)]
    exact (h _ w₁).2 _ (back_ball hb hr (small_ball (ball_subset_closedBall u)))
  have e := (left.congr_of_eventuallyEq germ.symm).unique right
  rw [← conformal_scale hb hr z₁] at e
  apply solved _ _ _ _ (deriv_nonzero hb hr (ball_subset_closedBall hz)) _ e
  rw [mem_ball,dist_zero_right] at z₁
  exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) z₁ (by decide))

#print axioms Positioned.location
#print axioms Positioned.change
end
end Bolza.Quasi.QCenter
