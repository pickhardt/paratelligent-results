import TrialMass

/-! # Normalization and holomorphic projection errors (§6.5) -/
namespace Bolza
noncomputable section
set_option maxHeartbeats 2000000

def diskRadius := Real.tanh 0.075
def diskConstant : ℝ := 1/(2*Real.sqrt Real.pi*diskRadius*(1-diskRadius^2))

theorem diskConstant_bounds : 0 ≤ diskConstant ∧ diskConstant ≤ 5 := by
  have U : Real.exp 0.075 ≤ 1.09 := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-0.075))
      (Real.exp_pos 0.075).le
    rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at H
    linarith only [H]
  have V : Real.exp (-0.075) ≤ 0.931 := by
    have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 0.075)
      (Real.exp_pos (-0.075)).le
    rw [Real.exp_neg,mul_inv_cancel₀ (Real.exp_pos _).ne'] at H
    rw [Real.exp_neg]
    linarith only [H]
  have p : 0 < (Real.exp 0.075+Real.exp (-0.075))/2 := by positivity
  have b : 0.06 ≤ diskRadius ∧ diskRadius ≤ 0.10 := by
    unfold diskRadius
    rw [Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,le_div_iff₀ p,div_le_iff₀ p]
    constructor
    · linarith only [V,Real.add_one_le_exp 0.075]
    · linarith only [U,Real.add_one_le_exp (-0.075)]
  have r : 1.7 ≤ Real.sqrt Real.pi := by
    nlinarith only [Real.sq_sqrt Real.pi_pos.le,Real.sqrt_nonneg Real.pi,Real.pi_gt_d2]
  have rb := mul_le_mul r b.1 (by norm_num) (Real.sqrt_nonneg _)
  have bb := pow_le_pow_left₀ (show 0 ≤ diskRadius by linarith only [b.1]) b.2 2
  have den : 0.20 ≤ 2*Real.sqrt Real.pi*diskRadius*(1-diskRadius^2) := by
    have R : 0.102 ≤ Real.sqrt Real.pi*diskRadius := by linarith only [rb]
    have B : 0.99 ≤ 1-diskRadius^2 := by linarith only [bb]
    linarith only [mul_le_mul R B (by norm_num) (by linarith only [R])]
  have pos : 0 < 2*Real.sqrt Real.pi*diskRadius*(1-diskRadius^2) := by linarith only [den]
  unfold diskConstant
  exact ⟨div_nonneg (by norm_num) pos.le, (div_le_iff₀ pos).mpr (by linarith only [den])⟩

/-- The scalar estimates before outward rounding. d is the L² gluing loss
and g the piecewise gradient loss. The variable e covers normalization in
both norms for both sectors, f additionally covers projection to the first
eigenspace. The losses q and m refer to the Beltrami triple and its averaged
squared norm. -/
structure ProjectionLoss (nq : ℝ) where
  d : ℝ
  g : ℝ
  e : ℝ
  f : ℝ
  s : ℝ
  p : ℝ
  q : ℝ
  m : ℝ
  d₀ : 0 ≤ d
  p₀ : 0 ≤ p
  s₀ : 0 ≤ s
  glue : d^2 ≤ 4*Real.pi*0.00000000001^2
  gradient : g^2 ≤ 4*Real.pi*(100*0.00000000001+0.0000000006)^2
  normalize : e*(0.39-d) ≤ max (2*d) (g+3*d)
  separation : 1.5*s ≤ 0.0000005
  first : f ≤ e + max (2*s) (Real.sqrt (4*s^4+6*s^2))
  projection : p ≤ 50*Real.sqrt 2*d
  disk : q*(nq-p-d) ≤ (diskConstant+0.535)*(p+d)
  averaged : m ≤ 2*0.535*q

theorem ProjectionLoss.bounds {nq : ℝ} (c : ProjectionLoss nq) (n : 0.06252 ≤ nq) :
    c.e ≤ 0.0000001 ∧ c.f ≤ 0.000002 ∧ c.q ≤ 0.000001 ∧ c.m ≤ 0.000002 := by
  have d : c.d ≤ 0.00000000004 := by nlinarith only [c.glue,Real.pi_lt_four]
  have g : c.g ≤ 0.000000007 := by nlinarith only [c.gradient,Real.pi_lt_four]
  have e : c.e ≤ 0.0000001 := by
    apply le_of_mul_le_mul_right _ (show 0 < 0.39-c.d by linarith only [d])
    apply c.normalize.trans
    exact max_le (by linarith only [d]) (by linarith only [d,g])
  have s : c.s ≤ 0.00000034 := by linarith only [c.separation]
  have f : c.f ≤ 0.000002 := by
    have zz : Real.sqrt (4*c.s^4+6*c.s^2) ≤ 0.000001 := by
      apply (Real.sqrt_le_iff).mpr
      exact ⟨by norm_num,by linarith only [pow_le_pow_left₀ c.s₀ s 4,pow_le_pow_left₀ c.s₀ s 2]⟩
    exact c.first.trans ((add_le_add e (max_le (show 2*c.s ≤ 0.000001 by linarith only [s]) zz)).trans
      (by norm_num))
  have p : c.p ≤ 0.000000003 := by
    have root : Real.sqrt 2 ≤ 1.5 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    linarith only [c.projection,mul_le_mul root d c.d₀ (by norm_num)]
  have q : c.q ≤ 0.000001 := by
    apply le_of_mul_le_mul_right _ (show 0 < nq-c.p-c.d by linarith only [n,p,d])
    linarith only [c.disk,n,p,d,mul_le_mul_of_nonneg_right diskConstant_bounds.2 (add_nonneg c.p₀ c.d₀)]
  exact ⟨e,f,q,by linarith only [c.averaged,q]⟩

end
end Bolza
