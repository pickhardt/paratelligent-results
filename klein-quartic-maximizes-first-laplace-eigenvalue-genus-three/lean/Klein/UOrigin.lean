import UPlace

/-! The split and compact embeddings jointly bound the last two
coordinates of a norm-one quaternion carrying zero to the triangle. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

theorem t_sq_at {x : ℝ} (hx : cubic x = 0) : t x^2 = x+2 := by
  unfold t
  unfold cubic at hx
  linear_combination (x+1)*hx

private theorem compact_place {x : ℝ} (hx : cubic x = 0) (ne : x ≠ eta) : x ≤ -0.41 := by
  have h : (x-eta)*(x^2+(1+eta)*x+eta^2+eta-2) = 0 := by
    have he := eta_spec.1
    unfold cubic at hx he
    linear_combination hx - he
  have v := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne)
  obtain ⟨_,_,be,_,_,_⟩ := bounds eta_spec.1 eta_spec.2
  by_contra! c
  nlinarith only [c,be.1,v,sq_nonneg (x+0.41)]

theorem radius_origin {z : ℂ} (m : z ∈ region) : ‖z‖ ≤ 0.3 := by
  obtain ⟨hz,hx,hy,h⟩ := m
  have a : ‖z‖ ≤ z.re + z.im := by
    have sq : ‖z‖^2 = z.re * z.re + z.im * z.im := by
      rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [sq,hx,hy,mul_nonneg hx hy]
  have b : z.re + z.im ≤ z.re + t eta*z.im :=
    add_le_add le_rfl (le_mul_of_one_le_left hy (by linarith only [trace_limits.1]))
  obtain ⟨_,_,be,_,_,_⟩ := bounds eta_spec.1 eta_spec.2
  have s : Real.sqrt (t eta^2-3) ≤ 0.5 := by
    rw [Real.sqrt_le_iff,t_sq_at eta_spec.1]
    exact ⟨by norm_num,by linarith only [be.2]⟩
  have e := mul_le_mul_of_nonneg_right s (show 0 ≤ 1+‖z‖^2 by positivity)
  by_contra! c
  nlinarith only [a,b,h,e,c,hz]

theorem small_cd (q : Hurwitz) (hq : q.nrd eta = 1) (m : q.act 0 ∈ region) :
    (q.c eta ^ 2 + q.d eta ^ 2 < 2) ∧ ∀ x, cubic x = 0 → q.c x ^ 2 + q.d x ^ 2 ≤ 1.69^2 := by
  have split_bound : q.c eta ^ 2 + q.d eta ^ 2 < 2 := by
    have e := radius_origin m
    simp only [act,upper,lowerRow,mul_zero,zero_add,norm_div,Complex.norm_conj] at e
    have l := (div_le_iff₀ (norm_pos_iff.mpr (q.alpha_ne hq))).mp e
    have p := pow_le_pow_left₀ (norm_nonneg _) l 2
    have k : ‖q.beta eta‖^2 ≤ 0.1 := by
      nlinarith only [p,(q.matrix_norm split_place).trans hq]
    rw [beta,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,
      Real.sq_sqrt (sub_nonneg.mpr split_place),Complex.sq_norm,Complex.normSq_apply,
      t_sq_at eta_spec.1] at k
    obtain ⟨_,_,be,_,_,_⟩ := bounds eta_spec.1 eta_spec.2
    have h := mul_le_mul_of_nonneg_right be.1
      (add_nonneg (sq_nonneg (q.c eta)) (sq_nonneg (q.d eta)))
    linarith only [k,h]
  refine ⟨split_bound,fun x hx => ?_⟩
  by_cases u : x = eta
  · subst x
    linarith only [split_bound]
  have v := q.split x
  rw [q.unit_at eta_spec.1 hx hq,t_sq_at hx] at v
  have w := mul_le_mul_of_nonneg_right (compact_place hx u)
    (add_nonneg (sq_nonneg (q.c x)) (sq_nonneg (q.d x)))
  linarith only [v,w,sq_nonneg (q.trace x),sq_nonneg (q.axis x)]

#print axioms small_cd
end
end Klein.Stability.Tiles.Triangulation.Hurwitz
