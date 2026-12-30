import RadialTails

/-! Four disks covering the common mirror. The inequalities defining
the two charts have been multiplied by the squared denominator of
the respective Möbius map. Reflect across the real line if y < 0. -/

namespace Bolza.Radial.Mirror
noncomputable section
set_option maxHeartbeats 2000000

def p : ℝ := Real.sqrt (Real.sqrt 2 - 1) / (1 + Real.sqrt (2 - Real.sqrt 2))

theorem parameter_bounds : 0.36455 ≤ p ∧ p ≤ 0.36458 := by
  have r := Real.sq_sqrt (x := 2) (by norm_num)
  have rp := Real.sqrt_nonneg 2
  have r1 : 1.4142135 ≤ Real.sqrt 2 := by nlinarith
  have r2 : Real.sqrt 2 ≤ 1.4142136 := by nlinarith
  have a := Real.sq_sqrt (x := Real.sqrt 2 - 1) (by linarith)
  have b := Real.sq_sqrt (x := 2 - Real.sqrt 2) (by linarith)
  have u := Real.sqrt_nonneg (Real.sqrt 2 - 1)
  have v := Real.sqrt_nonneg (2 - Real.sqrt 2)
  have u1 : 0.64359 ≤ Real.sqrt (Real.sqrt 2 - 1) := by nlinarith
  have u2 : Real.sqrt (Real.sqrt 2 - 1) ≤ 0.64360 := by nlinarith
  have v1 : 0.76536 ≤ Real.sqrt (2 - Real.sqrt 2) := by nlinarith
  have v2 : Real.sqrt (2 - Real.sqrt 2) ≤ 0.76537 := by nlinarith
  unfold p
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith

def inside (x y : ℝ) :=
  (p+x)^2 + y^2 ≤ 0.23*((1+p*x)^2 + (p*y)^2)

theorem lens (x y : ℝ) (h : inside x y) (k : inside (-x) y) :
    (1-0.23*p^2)*(x^2+y^2) + 2*p*(1-0.23)*|x| ≤ 0.23 - p^2 := by
  unfold inside at h k
  rcases le_total 0 x with l|l
  · rw [abs_of_nonneg l]; linarith only [h]
  · rw [abs_of_nonpos l]; linarith only [k]

private theorem strip {x y b a R : ℝ}
    (constraint : 0.9694*y^2 + 0.5614*|x| ≤ 0.09711)
    (hb : 0 ≤ b) (l : b ≤ y) (u : y ≤ b + 0.08)
    (width : 0.09711 - 0.9694*b^2 ≤ 0.5614*a) (disk : a^2 + 0.04^2 < R^2) :
    x^2 + (y-(b+0.04))^2 < R^2 := by
  have v : |x| ≤ a := by linarith [pow_le_pow_left₀ hb l 2]
  have w : x^2 ≤ a^2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) v 2
  nlinarith only [w,disk,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]

theorem cover (x y : ℝ) (h : inside x y) (k : inside (-x) y) :
    x^2 + y^2 < 0.32^2 ∧
     (x^2 + (|y|-0.04)^2 < 0.178^2 ∨
      x^2 + (|y|-0.12)^2 < 0.167^2 ∨
      x^2 + (|y|-0.20)^2 < 0.135^2 ∨
      x^2 + (|y|-0.28)^2 < 0.084^2) := by
  obtain ⟨pl,pu⟩ := parameter_bounds
  have a : 0.9694 ≤ 1-0.23*p^2 := by nlinarith
  have b : 0.5614 ≤ 2*p*(1-0.23) := by linarith
  have c : 0.23 - p^2 ≤ 0.09711 := by nlinarith
  have f := (add_le_add (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ x^2+y^2))
    (mul_le_mul_of_nonneg_right b (abs_nonneg x))).trans ((lens x y h k).trans c)
  have rad : x^2 + y^2 < 0.32^2 := by linarith [abs_nonneg x]
  have v : 0.9694*|y|^2 + 0.5614*|x| ≤ 0.09711 := by rw [sq_abs]; linarith [sq_nonneg x]
  refine ⟨rad,?_⟩
  rcases le_total |y| 0.08 with e|e
  · left
    simpa using strip (b:=0) (a:=0.173) (R:=0.178) v le_rfl (abs_nonneg _) (by simpa)
      (by norm_num) (by norm_num)
  right
  rcases le_total |y| 0.16 with g|g
  · left
    rw [show (0.12:ℝ) = 0.08 + 0.04 by norm_num]
    exact strip (a:=0.162) v (by norm_num) e (by linarith) (by norm_num) (by norm_num)
  right
  rcases le_total |y| 0.24 with j|j
  · left
    rw [show (0.20:ℝ) = 0.16 + 0.04 by norm_num]
    exact strip (a:=0.1288) v (by norm_num) g (by linarith) (by norm_num) (by norm_num)
  right
  rw [show (0.28:ℝ) = 0.24 + 0.04 by norm_num]
  exact strip (a:=0.0736) v (by norm_num) j (by nlinarith [sq_abs y,sq_nonneg x])
    (by norm_num) (by norm_num)

#print axioms cover
end
end Bolza.Radial.Mirror
