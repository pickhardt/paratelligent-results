import SixteenNeumann

/-! # Picone's identity on each nodal interval

The difference between the quadratic form and the derivative of the
boundary term is a single nonnegative square. No sign assumption on
the mode is required away from its zeros. -/
namespace Bolza.Tube.Eigenmode
noncomputable section
set_option maxHeartbeats 1800000

theorem picone_identity {ξ : ℝ} (e : Eigenmode ξ) {u v : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (v x) x) (a x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : e.y x ≠ 0) :
    HasDerivAt (fun t => e.q t * ((u t - a)^2 / e.y t))
      (v x ^ 2 * weight x - ξ * R^2 * ((u x - a)^2 * weight x) -
        weight x * (v x - (u x - a) / e.y x * (e.q x / weight x))^2) x := by
  have h := (e.dq x hx).mul ((((hu x).sub_const a).pow 2).div (e.dy x hx) hy)
  have hw : weight x ≠ 0 := (weight_pos x).ne'
  convert h using 1
  norm_num
  field_simp
  ring

theorem picone {ξ : ℝ} (e : Eigenmode ξ) {u v : ℝ → ℝ}
    (hu : ∀ x, HasDerivAt u (v x) x) (a x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : e.y x ≠ 0) :
    ∃ b : ℝ, HasDerivAt (fun t => e.q t * ((u t - a)^2 / e.y t)) b x ∧
      b ≤ v x ^ 2 * weight x - ξ * R^2 * ((u x - a)^2 * weight x) :=
  ⟨_, e.picone_identity hu a x hx hy,
    sub_le_self _ (mul_nonneg (weight_pos x).le (sq_nonneg _))⟩

#print axioms picone_identity
#print axioms picone
end
end Bolza.Tube.Eigenmode
