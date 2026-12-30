import NWalk
import Mathlib.Data.Complex.ExponentialBounds

/-! # The two numerical constants of a tile
Both follow from the cuff half-lengths: the altitude of a right-angled
hexagon is determined by its three alternate sides. -/
namespace Klein.Hex
open Real
noncomputable section

theorem altitude {u v w p : Sp} (uu : lo u u = -1) (vv : lo v v = -1) (ww : lo w w = -1)
    (pp : lo p p = -1) (pu : lo p u = 0) (pv : lo p v = 0) (pos : 0 < lo p w)
    (a₀ : 3.62 ≤ lo u v) (a₁ : lo u v ≤ 4.16) (b₀ : 3.62 ≤ lo u w) (c₀ : 3.62 ≤ lo v w) :
    2.7 ≤ lo p w := by
  have A := vol_mul u v w u v p
  have B := vol_mul u v p u v p
  have K := vol_mul u v w u v w
  rw [lo_comm v u,lo_comm w u,lo_comm w v,lo_comm u p,lo_comm v p,lo_comm w p] at A
  rw [lo_comm v u,lo_comm u p,lo_comm v p] at B
  rw [lo_comm v u,lo_comm w u,lo_comm w v] at K
  simp only [uu,vv,ww,pp,pu,pv] at A B K
  set a := lo u v
  set b := lo u w
  set c := lo v w
  set h := lo p w
  set x := vol u v w
  set y := vol u v p
  have k : x^2 = a^2+b^2+c^2+2*a*b*c-1 := by linear_combination K
  have q : y^2 = a^2-1 := by linear_combination B
  have m : x*y = h*(1-a^2) := by linear_combination A
  have e : (a^2+b^2+c^2+2*a*b*c-1)*(a^2-1) = h^2*(a^2-1)^2 := by
    rw [←k,←q]
    linear_combination (x*y+h*(1-a^2))*m - h^2*(y^2+a^2-1)*q
  have s : 0 < a^2-1 := by nlinarith only [a₀]
  have f : a^2+b^2+c^2+2*a*b*c-1 = h^2*(a^2-1) := by
    apply mul_right_cancel₀ s.ne'
    linear_combination e
  have bc : 13.1 ≤ b*c := by nlinarith only [b₀,c₀]
  have abc : 13.1*a ≤ a*b*c := by nlinarith only [bc,a₀]
  have low : 7.29*(a^2-1) ≤ h^2*(a^2-1) := by nlinarith only [f,abc,b₀,c₀,a₀,a₁]
  have := le_of_mul_le_mul_right low s
  nlinarith only [this,pos]

/-- The cuff half-lengths of the short branch. -/
theorem half_bounds {L : ℝ} (lo₀ : 3.92932 < L) (hi : L < 4.19) :
    3.62 ≤ cosh (L/2) ∧ cosh (L/2) ≤ 4.16 := by
  have mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : cosh x ≤ cosh y := by
    rw [cosh_le_cosh,abs_of_nonneg hx,abs_of_nonneg (hx.trans h)]; exact h
  have e₁ := Real.exp_one_gt_d9
  have e₂ := Real.exp_one_lt_d9
  constructor
  · refine le_trans ?_ (mono (by norm_num) (show (1.96466:ℝ) ≤ L/2 by linarith only [lo₀]))
    have h : exp 2 = exp 1^2 := by rw [←exp_nat_mul]; norm_num
    have g : 1-0.03534 ≤ exp (-0.03534:ℝ) := by have := add_one_le_exp (-0.03534:ℝ); linarith only [this]
    have z : exp (1.96466:ℝ) = exp 2*exp (-0.03534) := by rw [←exp_add]; norm_num
    have low : 7.12 ≤ exp (1.96466:ℝ) := by
      rw [z,h]
      have : 7.389 ≤ exp 1^2 := by nlinarith only [e₁]
      nlinarith only [this,g]
    have hp := exp_pos (1.96466:ℝ)
    have inv : exp (-1.96466:ℝ)*exp 1.96466 = 1 := by rw [←exp_add]; norm_num
    rw [cosh_eq]
    have up : exp (1.96466:ℝ) ≤ 7.389057 := by
      rw [z,h]
      have q : exp (-0.03534:ℝ) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
      have r : exp 1^2 ≤ 7.389057 := by nlinarith only [e₁,e₂]
      nlinarith only [q,r,exp_pos (-0.03534:ℝ)]
    have down : 0.135 ≤ exp (-1.96466:ℝ) := by nlinarith only [inv,up,exp_pos (-1.96466:ℝ)]
    linarith only [low,down]
  · refine (mono (by linarith only [lo₀]) (show L/2 ≤ (2.095:ℝ) by linarith only [hi])).trans ?_
    have h : exp 2 = exp 1^2 := by rw [←exp_nat_mul]; norm_num
    have z : exp (2.095:ℝ) = exp 2*exp 0.095 := by rw [←exp_add]; norm_num
    have g : 1-0.095 ≤ exp (-0.095:ℝ) := by have := add_one_le_exp (-0.095:ℝ); linarith only [this]
    have i : exp (-0.095:ℝ)*exp 0.095 = 1 := by rw [←exp_add]; norm_num
    have u : exp (0.095:ℝ) ≤ 1.105 := by nlinarith only [g,i,exp_pos (0.095:ℝ)]
    have r : exp 1^2 ≤ 7.389057 := by nlinarith only [e₁,e₂]
    have up : exp (2.095:ℝ) ≤ 8.166 := by rw [z,h]; nlinarith only [u,r,exp_pos (0.095:ℝ)]
    have d : exp (-2.095:ℝ) ≤ 0.136 := by
      have : exp (-2.095:ℝ) ≤ exp (-2) := exp_le_exp.mpr (by norm_num)
      have k : exp (-2:ℝ)*exp 2 = 1 := by rw [←exp_add]; norm_num
      have : 7.389 ≤ exp 2 := by rw [h]; nlinarith only [e₁]
      nlinarith only [this,k,‹exp (-2.095:ℝ) ≤ exp (-2)›,exp_pos (-2:ℝ)]
    rw [cosh_eq]
    linarith only [up,d]

theorem whole {L : ℝ} (pos : 0 < L) (hi : L < 4.19) : cosh L < 34 := by
  have e : cosh L = 2*cosh (L/2)^2 - 1 := by
    rw [show L = 2*(L/2) by ring,cosh_two_mul,show 2*(L/2)/2 = L/2 by ring]
    linear_combination -cosh_sq_sub_sinh_sq (L/2)
  have c : cosh (L/2) ≤ 4.16 := by
    by_cases h : 3.92932 < L
    · exact (half_bounds h hi).2
    · refine le_trans ?_ (half_bounds (L := 4) (by norm_num) (by norm_num)).2
      rw [cosh_le_cosh,abs_of_pos (half_pos pos),abs_of_pos (by norm_num)]
      linarith only [h]
  have o := one_le_cosh (L/2)
  rw [e]
  nlinarith only [c,o]

#print axioms altitude
#print axioms half_bounds
#print axioms whole
end
end Klein.Hex
