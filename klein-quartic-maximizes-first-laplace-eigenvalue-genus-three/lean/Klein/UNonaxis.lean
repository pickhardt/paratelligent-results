import UPlace

/-! The first nontrivial coefficient shell sends the origin past the
curved wall whenever its image is in the first quadrant. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 29000

private theorem first_shell {c d a b t : ℝ}
    (one : c ^ 2 + d ^ 2 = 1) (ab : a ^ 2 + b ^ 2 = 1 + t ^ 2)
    (info : (d = 0 ∧ a ^ 2 = 1) ∨ (c = 0 ∧ b ^ 2 = 1)) :
    (c*a-d*b)^2 = 1 ∧ (c*b+d*a)^2 = t^2 := by
  rcases info with ⟨e,h⟩|⟨e,h⟩
  · subst d
    have hc : c^2 = 1 := by simpa using one
    have hb : b^2 = t^2 := by linarith only [h,ab]
    simp [mul_pow,hc,h,hb]
  · subst c
    have hd : d^2 = 1 := by simpa using one
    have ha : a^2 = t^2 := by linarith only [h,ab]
    simp [mul_pow,hd,h,ha]

theorem exclude_one (q : Hurwitz) (hq : q.nrd eta = 1) (m : q.act 0 ∈ region)
    (one : q.c eta ^ 2 + q.d eta ^ 2 = 1)
    (info : (q.d eta = 0 ∧ q.trace eta ^ 2 = 1) ∨
      (q.c eta = 0 ∧ q.axis eta ^ 2 = 1)) : False := by
  have ab : q.trace eta ^ 2 + q.axis eta ^ 2 = 1 + t eta ^ 2 := by
    have s := q.split eta
    rw [hq,one] at s
    linarith only [s]
  obtain ⟨r,i⟩ := first_shell one ab info
  have den : ‖q.alpha eta‖^2 = (1+t eta^2)/4 := by
    rw [Complex.sq_norm,Complex.normSq_apply,alpha]
    dsimp only
    linear_combination ab / 4
  have e : q.act 0 * (↑((1+t eta^2)/4 : ℝ) : ℂ) = q.beta eta * q.alpha eta := by
    have n : conj (q.alpha eta) ≠ 0 := by simpa using q.alpha_ne hq
    rw [←den,←Motion.mulbar,act,upper,lowerRow,mul_zero,mul_zero,zero_add,zero_add,
      mul_comm (q.alpha eta),←mul_assoc,div_mul_cancel₀ _ n]
  rw [Complex.ext_iff] at e
  simp only [alpha,beta,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im] at e
  let s := Real.sqrt (t eta^2-3)
  have hs : 0 < s := radial_limits.1
  have ht : 0 < t eta := by linarith only [trace_limits.1]
  have x : (1+t eta^2)*(q.act 0).re = s := by
    have l : (1+t eta^2)*(q.act 0).re = s*(q.c eta*q.trace eta-q.d eta*q.axis eta) := by
      unfold s
      linear_combination 4 * e.1
    apply (sq_eq_sq₀ (mul_nonneg (by positivity) m.2.1) hs.le).mp
    rw [l,mul_pow,r,mul_one]
  have y : (1+t eta^2)*(q.act 0).im = s*t eta := by
    have l : (1+t eta^2)*(q.act 0).im = s*(q.c eta*q.axis eta+q.d eta*q.trace eta) := by
      unfold s
      linear_combination 4 * e.2
    apply (sq_eq_sq₀ (mul_nonneg (by positivity) m.2.2.1) (mul_nonneg hs.le ht.le)).mp
    rw [l,mul_pow,i,mul_pow]
  have line : (q.act 0).re + t eta * (q.act 0).im = s := by
    apply mul_left_cancel₀ (show 1 + t eta ^ 2 ≠ 0 by positivity)
    linear_combination x + t eta * y
  have arc : 2*s ≤ s*(1+‖q.act 0‖^2) := by
    have h := m.2.2.2
    rw [line] at h
    exact h
  have bad := le_of_mul_le_mul_left ((mul_comm s 2).le.trans arc) hs
  nlinarith only [bad,m.1,norm_nonneg (q.act 0)]

#print axioms exclude_one
end
end Klein.Stability.Tiles.Triangulation.Hurwitz
