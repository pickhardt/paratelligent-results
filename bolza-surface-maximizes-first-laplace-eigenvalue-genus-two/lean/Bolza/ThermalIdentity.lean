import ThermalMoments
namespace Bolza.Thermal
open Set MeasureTheory Real Filter
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

/-- The defect from replacing tanh by one in the hyperbolic Plancherel density. -/
def defect (x : ℝ) := x * exp (-(0.35*x^2)) *
  (exp (-(2*π*x))/(1+exp (-(2*π*x))))

theorem defectFinite : IntegrableOn defect (Ioi (0:ℝ)) := by
  have h := finite (a:=2) (by norm_num) (show 0 < 2*π by positivity)
  apply h.mono' (by apply Continuous.aestronglyMeasurable; unfold defect; fun_prop (disch := intro x; positivity))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have p : 0 ≤ x := le_of_lt hx
  have b : exp (-(0.35*x^2)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have c := exp_pos (-(2*π*x))
  unfold defect monomial
  rw [norm_of_nonneg (by positivity),show (2:ℝ)-1=↑(1:ℕ) by norm_num,rpow_natCast,pow_one]
  exact mul_le_mul (mul_le_of_le_one_right p b)
    (div_le_self c.le (by linarith)) (by positivity) p

/-- A short Euler acceleration of z/(1+z). Multiplying by 1+z
leaves exactly z(1-z)^8/256 as the error numerator. -/
def acc (z : ℝ) := 
  (255/256)*z^1 +
  (-247/256)*z^2 +
  (219/256)*z^3 +
  (-163/256)*z^4 +
  (93/256)*z^5 +
  (-37/256)*z^6 +
  (9/256)*z^7 +
  (-1/256)*z^8

theorem accBound {z : ℝ} (p : 0 < z) (q : z ≤ 1) : 0 ≤ acc z ∧ acc z ≤ z/(1+z) := by
  have t : acc z * (1+z) = z - z*(1-z)^8/256 := by unfold acc; ring
  constructor
  · apply nonneg_of_mul_nonneg_left _ (show 0 < 1+z by positivity)
    rw [t]
    have r : (1-z)^8 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    nlinarith only [p,mul_le_mul_of_nonneg_left r p.le]
  · rw [le_div_iff₀ (by positivity),t]
    linarith only [mul_nonneg p.le (show 0 ≤ (1-z)^8 by positivity)]

def approx (x : ℝ) := 
  (255/256) * term (6.2832*↑(1:ℕ)) x +
  (-247/256) * term (6.2832*↑(2:ℕ)) x +
  (219/256) * term (6.2832*↑(3:ℕ)) x +
  (-163/256) * term (6.2832*↑(4:ℕ)) x +
  (93/256) * term (6.2832*↑(5:ℕ)) x +
  (-37/256) * term (6.2832*↑(6:ℕ)) x +
  (9/256) * term (6.2832*↑(7:ℕ)) x +
  (-1/256) * term (6.2832*↑(8:ℕ)) x

theorem approxLe (x : ℝ) (hx : 0 < x) : approx x ≤ defect x := by
  let z := exp (-(6.2832*x))
  let w := exp (-(2*π*x))
  have eq (i : ℕ) : exp (-(6.2832*↑i*x)) = z^i := by
    unfold z
    rw [← exp_nat_mul]; congr 1; ring
  have pin : z ≤ w := by
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right pi_lt_d4.le hx.le]
  have z0 : 0 < z := exp_pos _
  have w0 : 0 < w := exp_pos _
  have z1 : z ≤ 1 := exp_le_one_iff.mpr (by linarith)
  obtain ⟨lo,hi⟩ := accBound z0 z1
  have h : z/(1+z) ≤ w/(1+w) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  calc
    approx x = x * (1-0.35*x^2) * acc z := by
      unfold approx term acc
      simp only [eq]; ring
    _ ≤ x * exp (-(0.35*x^2)) * acc z := by
      apply mul_le_mul_of_nonneg_right _ lo
      exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-(0.35*x^2))]) hx.le
    _ ≤ defect x := mul_le_mul_of_nonneg_left (hi.trans h) (by positivity)

theorem estimate : 0.019531 ≤ ∫ x in Ioi (0:ℝ), defect x := by
  obtain ⟨i1,e1⟩ := termInt (show 0 < 6.2832*↑(1:ℕ) by norm_num)
  have h1 := i1.const_mul (255/256:ℝ)
  obtain ⟨i2,e2⟩ := termInt (show 0 < 6.2832*↑(2:ℕ) by norm_num)
  have h2 := i2.const_mul (-247/256:ℝ)
  have g2 := h1.add h2
  obtain ⟨i3,e3⟩ := termInt (show 0 < 6.2832*↑(3:ℕ) by norm_num)
  have h3 := i3.const_mul (219/256:ℝ)
  have g3 := g2.add h3
  obtain ⟨i4,e4⟩ := termInt (show 0 < 6.2832*↑(4:ℕ) by norm_num)
  have h4 := i4.const_mul (-163/256:ℝ)
  have g4 := g3.add h4
  obtain ⟨i5,e5⟩ := termInt (show 0 < 6.2832*↑(5:ℕ) by norm_num)
  have h5 := i5.const_mul (93/256:ℝ)
  have g5 := g4.add h5
  obtain ⟨i6,e6⟩ := termInt (show 0 < 6.2832*↑(6:ℕ) by norm_num)
  have h6 := i6.const_mul (-37/256:ℝ)
  have g6 := g5.add h6
  obtain ⟨i7,e7⟩ := termInt (show 0 < 6.2832*↑(7:ℕ) by norm_num)
  have h7 := i7.const_mul (9/256:ℝ)
  have g7 := g6.add h7
  obtain ⟨i8,e8⟩ := termInt (show 0 < 6.2832*↑(8:ℕ) by norm_num)
  have h8 := i8.const_mul (-1/256:ℝ)
  refine le_trans ?_ (setIntegral_mono_on (g7.add h8) defectFinite measurableSet_Ioi (fun x hx => approxLe x hx))
  rw [integral_add' g7 h8]
  rw [integral_add' g6 h7]
  rw [integral_add' g5 h6]
  rw [integral_add' g4 h5]
  rw [integral_add' g3 h4]
  rw [integral_add' g2 h3]
  rw [integral_add' h1 h2]
  simp only [integral_const_mul,e1,e2,e3,e4,e5,e6,e7,e8]
  norm_num

theorem identityBound : exp (-0.0875) * (1/0.35 - 4 * ∫ x in Ioi (0:ℝ), defect x) ≤ 2.5462 := by
  have p : 1 / 0.91622 ≤ exp 0.0875 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have b : exp (-0.0875) ≤ 0.91622 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left
    (show 1/0.35 - 4 * ∫ x in Ioi (0:ℝ), defect x ≤ 1/0.35 - 4*0.019531 by
      linarith only [estimate]) (exp_pos _).le) (by linarith only [b])
#print axioms identityBound
end
end Bolza.Thermal
