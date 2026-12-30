import RTrace

/-! Bound the coefficients of a trace in the integral power basis.
Replace each embedding by the center of its isolating interval. The
resulting three linear constraints have one common error bound, itself
controlled by the final two coefficients. -/
namespace Klein.Stability.Tiles.Triangulation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

private theorem shift_embedding {a b c x y R : ℝ} (h : |a + b*x + c*x^2| ≤ R)
    (e : |y-x| ≤ 0.001) (m : |y+x| ≤ 4) :
    |a + b*y + c*y^2| ≤ R + (0.001*|b| + 0.004*|c|) := by
  rw [show a + b*y + c*y^2 =
      a + b*x + c*x^2 + (b*(y-x)+c*((y-x)*(y+x))) by ring]
  refine (abs_add_le _ _).trans (add_le_add h ((abs_add_le _ _).trans ?_))
  rw [abs_mul,abs_mul,abs_mul]
  have d : |y-x| * |y+x| ≤ 0.004 := by
    exact (mul_le_mul e m (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [mul_comm (0.001:ℝ),mul_comm (0.004:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left e (abs_nonneg b))
    (mul_le_mul_of_nonneg_left d (abs_nonneg c))

theorem short_box {e u v : ℝ} (he : 1.246 ≤ e ∧ e ≤ 1.248)
    (hu : -0.446 ≤ u ∧ u ≤ -0.444) (hv : -1.803 ≤ v ∧ v ≤ -1.801)
    (a b c : ℤ) (ha : |(a:ℝ)+b*e+c*e^2| ≤ 7.31)
    (hb : |(a:ℝ)+b*u+c*u^2| ≤ 2) (hc : |(a:ℝ)+b*v+c*v^2| ≤ 2) :
    |a| ≤ 3 ∧ |b| ≤ 4 ∧ |c| ≤ 2 := by
  have p := abs_le.mp (shift_embedding ha (y:=1.247)
    (by rw [abs_le];constructor <;> linarith only [he])
    (by rw [abs_le];constructor <;> linarith only [he]))
  have q := abs_le.mp (shift_embedding hb (y:=-0.445)
    (by rw [abs_le];constructor <;> linarith only [hu])
    (by rw [abs_le];constructor <;> linarith only [hu]))
  have t := abs_le.mp (shift_embedding hc (y:=-1.802)
    (by rw [abs_le];constructor <;> linarith only [hv])
    (by rw [abs_le];constructor <;> linarith only [hv]))
  generalize err : (0.001 * |(b:ℝ)| + 0.004 * |(c:ℝ)|) = D at p q t
  have hd : 0 ≤ D := by rw [←err];positivity
  have B : |(b:ℝ)| ≤ 4.1+D := by
    rw [abs_le]
    constructor <;> linarith only [p,q,t,hd]
  have C : |(c:ℝ)| ≤ 2.8+D := by
    rw [abs_le]
    constructor <;> linarith only [p,q,t,hd]
  have small : D ≤ 0.02 := by linarith only [B,C,err]
  have A : |(a:ℝ)| < 4 := by
    rw [abs_lt]
    constructor <;> linarith only [p,q,t,small]
  have x : |a| < 4 := by exact_mod_cast A
  have y : |b| < 5 := by
    exact_mod_cast (show |(b:ℝ)| < 5 by linarith only [B,small])
  have z : |c| < 3 := by
    exact_mod_cast (show |(c:ℝ)| < 3 by linarith only [C,small])
  omega

#print axioms short_box
end
end Klein.Stability.Tiles.Triangulation
