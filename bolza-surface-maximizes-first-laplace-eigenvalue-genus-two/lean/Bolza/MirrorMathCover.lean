import RadialMirror

/-! The four exact rational radii for the numerical mirror calculation. The last
disk has the tightest derivative budget, so we retain seven decimal places. -/
namespace Bolza.Radial.Mirror
noncomputable section
set_option maxHeartbeats 2500000

def numer (j : ℕ) : ℕ := [1775001,1667520,1348020,836583][j]?.getD 0
def radius (j : ℕ) : ℝ := (numer j : ℝ)/10000000
def height (j : ℕ) : ℝ := (2*(j:ℝ)+1)/25

theorem radius_bounds (j : ℕ) (hj : j < 4) : 0 < radius j ∧ radius j < 18/100 := by
  have e : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> norm_num [radius,numer]

theorem height_bounds (j : ℕ) (hj : j < 4) : 0 ≤ height j ∧ height j ≤ 28/100 := by
  have e : (j:ℝ) ≤ 3 := by exact_mod_cast (show j ≤ 3 by omega)
  unfold height
  constructor
  · positivity
  · linarith

theorem precise : 0.36456685 ≤ p ∧ p ≤ 0.36456687 := by
  have r1 : 1.4142135623 ≤ Real.sqrt 2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have r2 : Real.sqrt 2 ≤ 1.4142135624 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have u1 : 0.643594252 ≤ Real.sqrt (Real.sqrt 2 - 1) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have u2 : Real.sqrt (Real.sqrt 2 - 1) ≤ 0.643594254 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have v1 : 0.765366864 ≤ Real.sqrt (2 - Real.sqrt 2) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have v2 : Real.sqrt (2 - Real.sqrt 2) ≤ 0.765366866 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  unfold p
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith

private theorem strip' {x y b a : ℝ} {j : ℕ}
    (constraint : 0.969430929*y^2 + 0.561432949*|x| ≤ 0.097091012)
    (hb : 0 ≤ b) (l : b ≤ y) (u : y ≤ b + 0.08)
    (width : 0.097091012 - 0.969430929*b^2 ≤ 0.561432949*a)
    (hc : height j = b+0.04) (disk : a^2 + 0.04^2 < (radius j)^2) :
    x^2 + (y-height j)^2 < (radius j)^2 := by
  have v : |x| ≤ a := by linarith [pow_le_pow_left₀ hb l 2]
  have w : x^2 ≤ a^2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) v 2
  rw [hc]
  nlinarith only [w,disk,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]

theorem precise_cover (x y : ℝ) (h : inside x y) (k : inside (-x) y) :
    ∃ j < 4, x^2 + (|y|-height j)^2 < (radius j)^2 := by
  obtain ⟨pl,pu⟩ := precise
  have a : 0.969430929 ≤ 1-0.23*p^2 := by linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ p) pu 2]
  have b : 0.561432949 ≤ 2*p*(1-0.23) := by linarith
  have c : 0.23 - p^2 ≤ 0.097091012 := by linarith only [pow_le_pow_left₀ (by norm_num) pl 2]
  have f := (add_le_add (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ x^2+y^2))
    (mul_le_mul_of_nonneg_right b (abs_nonneg x))).trans ((lens x y h k).trans c)
  have rad := (cover x y h k).1
  have v : 0.969430929*|y|^2 + 0.561432949*|x| ≤ 0.097091012 := by rw [sq_abs]; linarith [sq_nonneg x]
  rcases le_total |y| 0.08 with e|e
  · exact ⟨0,by decide,strip' (j:=0) (b:=0) (a:=0.17293430) v le_rfl (abs_nonneg _) (by simpa)
      (by norm_num) (by norm_num [height]) (by norm_num [radius,numer])⟩
  rcases le_total |y| 0.16 with g|g
  · exact ⟨1,by decide,strip' (j:=1) (b:=0.08) (a:=0.16188337) v (by norm_num) e (by linarith)
      (by norm_num) (by norm_num [height]) (by norm_num [radius,numer])⟩
  rcases le_total |y| 0.24 with j|j
  · exact ⟨2,by decide,strip' (j:=2) (b:=0.16) (a:=0.12873057) v (by norm_num) g (by linarith)
      (by norm_num) (by norm_num [height]) (by norm_num [radius,numer])⟩
  exact ⟨3,by decide,strip' (j:=3) (b:=0.24) (a:=0.07347590) v (by norm_num) j (by nlinarith only [rad,sq_abs y,sq_nonneg x])
    (by norm_num) (by norm_num [height]) (by norm_num [radius,numer])⟩

#print axioms precise_cover
end
end Bolza.Radial.Mirror
