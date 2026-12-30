import QDMeromorphic

/-! A uniform growth bound for the seven character quotients. The triangle
inequalities for |u| and |u+1| control the two quotients and the product
of the two reciprocals. Each Laurent monomial then costs at most six
factors, including those whose total pole order exceeds six. -/
namespace Klein.Stability.Tiles.Triangulation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 28000

private theorem three_values {Y Z C : ℝ}
    (a : 1 ≤ C) (b : (Y^7)^2 ≤ C) (c : (Z^7)^2 ≤ C) :
    (max 1 (max Y Z))^14 ≤ C := by
  rcases max_choice 1 (max Y Z) with h|h
  · rw [h,one_pow]; exact a
  rw [h,show 14 = 7 * 2 by decide,pow_mul]
  rcases max_choice Y Z with e|e
  · rw [e]; exact b
  · rw [e]; exact c

theorem sheet_growth (R S Y Z : ℝ) (r : 0 < R) (s : 0 < S) (y : 0 < Y) (z : 0 < Z)
    (a : R ≤ S+1) (b : S ≤ R+1) (c : 1 ≤ R+S)
    (d : Y^7 = 1/(R^2*S)) (e : Z^7 = S^2/R^3)
    (m : ℝ) (hm : m = 1 ∨ m = Y ∨ m = Z ∨ m = Y^2 ∨ m = Y*Z ∨ m = Z^2 ∨ m = Z/Y) :
    (max 1 (max Y Z))^14 ≤ 65536 * (1 + R^6 + (R⁻¹)^6 + (S⁻¹)^6) * m^7 := by
  have _positive := mul_pos y z
  let W := max (max 1 R) (max R⁻¹ S⁻¹)
  have h1 : 1 ≤ W := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR : R ≤ W := le_trans (le_max_right _ _) (le_max_left _ _)
  have hI : R⁻¹ ≤ W := le_trans (le_max_left _ _) (le_max_right _ _)
  have hJ : S⁻¹ ≤ W := le_trans (le_max_right _ _) (le_max_right _ _)
  have big : (2*W)^6 ≤ 65536 * (1 + R^6 + (R⁻¹)^6 + (S⁻¹)^6) := by
    have h : W^6 ≤ 1 + R^6 + (R⁻¹)^6 + (S⁻¹)^6 := by
      unfold W
      rcases max_choice (max 1 R) (max R⁻¹ S⁻¹) with t|t
      · rw [t]
        rcases max_choice 1 R with u|u <;> rw [u] <;>
          linarith [show 0 ≤ R^6 by positivity,show 0 ≤ (R⁻¹)^6 by positivity,
            show 0 ≤ (S⁻¹)^6 by positivity]
      · rw [t]
        rcases max_choice R⁻¹ S⁻¹ with u|u <;> rw [u] <;>
          linarith [show 0 ≤ R^6 by positivity,show 0 ≤ (R⁻¹)^6 by positivity,
            show 0 ≤ (S⁻¹)^6 by positivity]
    rw [mul_pow]
    linarith [show 0 ≤ W^6 by positivity]
  let small := fun x : ℝ => 0 ≤ x ∧ x ≤ 2 * W
  have pR : small R := ⟨r.le,by linarith⟩
  have pS : small S := ⟨s.le,by linarith⟩
  have pI : small R⁻¹ := ⟨by positivity,by linarith⟩
  have pJ : small S⁻¹ := ⟨by positivity,by linarith⟩
  have pA : small (R/S) := by
    refine ⟨by positivity, le_trans (div_le_div_of_nonneg_right a s.le) ?_⟩
    rw [add_div,div_self s.ne',one_div]
    linarith
  have pB : small (S/R) := by
    refine ⟨by positivity, le_trans (div_le_div_of_nonneg_right b r.le) ?_⟩
    rw [add_div,div_self r.ne',one_div]
    linarith
  have pD : small (1/(R*S)) := by
    refine ⟨by positivity,le_trans (div_le_div_of_nonneg_right c (mul_pos r s).le) ?_⟩
    rw [show (R+S)/(R*S) = R⁻¹+S⁻¹ by field_simp;ring]
    linarith
  have bound (i j : ℕ) {x y : ℝ} (hx : small x) (hy : small y) (h : i+j ≤ 6)
      {m N : ℝ} (hm : 0 ≤ m) (id : N = x^i * y^j * m) :
      N ≤ 65536 * (1 + R^6 + (R⁻¹)^6 + (S⁻¹)^6) * m := by
    rw [id]
    apply mul_le_mul_of_nonneg_right _ hm
    have hxy : x^i * y^j ≤ (2*W)^i * (2*W)^j :=
      mul_le_mul (pow_le_pow_left₀ hx.1 hx.2 i) (pow_le_pow_left₀ hy.1 hy.2 j)
        (pow_nonneg hy.1 j) (pow_nonneg (by linarith) i)
    rw [← pow_add] at hxy
    exact hxy.trans ((pow_le_pow_right₀ (by linarith : 1 ≤ 2*W) h).trans big)
  have sq (x : ℝ) : (x^2)^7 = (x^7)^2 := by ring
  rcases hm with hm|hm|hm|hm|hm|hm|hm <;> rw [hm] <;>
    apply three_values <;> simp only [one_pow,sq,mul_pow Y Z 7,div_pow Z Y 7,d,e]
  · apply bound 0 0 pI pJ (by decide) (by positivity)
    field_simp
  · apply bound 2 2 pD pI (by decide) (by positivity)
    field_simp
    ring
  · apply bound 4 2 pB pI (by decide) (by positivity)
    field_simp
    ring
  · apply bound 2 1 pR pS (by decide) (by positivity)
    field_simp
  · apply bound 1 1 pD pI (by decide) (by positivity)
    field_simp
    ring
  · apply bound 4 1 pB pS (by decide) (by positivity)
    field_simp
    ring
  · apply bound 2 1 pA pR (by decide) (by positivity)
    field_simp
    ring
  · apply bound 1 3 pD pJ (by decide) (by positivity)
    field_simp
    ring
  · apply bound 2 1 pB pI (by decide) (by positivity)
    field_simp
    ring
  · apply bound 4 2 pR pS (by decide) (by positivity)
    field_simp
    ring
  · apply bound 0 0 pI pJ (by decide) (by positivity)
    field_simp
  · apply bound 2 4 pB pS (by decide) (by positivity)
    field_simp
    ring
  · apply bound 1 4 pA pR (by decide) (by positivity)
    field_simp
    ring
  · apply bound 1 2 pA pJ (by decide) (by positivity)
    field_simp
    ring
  · apply bound 1 2 pB pS (by decide) (by positivity)
    field_simp
    ring
  · apply bound 4 2 pA pR (by decide) (by positivity)
    field_simp
    ring
  · apply bound 2 4 pA pJ (by decide) (by positivity)
    field_simp
    ring
  · apply bound 0 0 pI pJ (by decide) (by positivity)
    field_simp
  · apply bound 1 2 pA pJ (by decide) (by positivity)
    field_simp
    ring
  · apply bound 3 2 pD pJ (by decide) (by positivity)
    field_simp
    ring
  · apply bound 1 4 pB pI (by decide) (by positivity)
    field_simp
    ring

/-- The last quotient decays at infinity. -/
theorem flux_last (R S Y Z : ℝ) (r : 0 < R) (s : 0 < S) (y : 0 < Y) (z : 0 < Z)
    (a : R ≤ S+1) (b : S ≤ R+1) (c : 1 ≤ R+S)
    (d : Y^7 = 1/(R^2*S)) (e : Z^7 = S^2/R^3) (h : 2 ≤ R) :
    R * (max 1 (max Y Z))^14 ≤ 65536 * (Z/Y)^7 := by
  have _triangle := lt_of_lt_of_le zero_lt_one c
  have hr : 1 ≤ R := by linarith
  have hs : 1 ≤ S := by linarith
  have hy : Y^7 ≤ 1 := by
    rw [d,div_le_iff₀ (by positivity : 0 < R^2*S),one_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr) hs
  have hz : Z^7 ≤ 4 := by
    rw [e,div_le_iff₀ (by positivity : 0 < R^3)]
    calc
      S^2 ≤ (2*R)^2 := pow_le_pow_left₀ s.le (by linarith) _
      _ = 4 * R^2 := by ring
      _ ≤ 4 * R^3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide)) (by norm_num)
  have small : (max 1 (max Y Z))^14 ≤ 16 := by
    apply three_values (by norm_num)
    · exact le_trans (pow_le_pow_left₀ (by positivity) hy 2) (by norm_num)
    · exact le_trans (pow_le_pow_left₀ (by positivity) hz 2) (by norm_num)
  have main : R ≤ 4 * (Z/Y)^7 := by
    rw [div_pow,e,d,show S^2/R^3 / (1/(R^2*S)) = S^3/R by field_simp; ring]
    rw [← mul_div_assoc, le_div_iff₀ r]
    calc
      R * R ≤ (2*S)^2 := by rw [← sq]; exact pow_le_pow_left₀ r.le (by linarith) _
      _ = 4 * S^2 := by ring
      _ ≤ 4 * S^3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left small r.le]
#print axioms flux_last

#print axioms sheet_growth
end
end Klein.Stability.Tiles.Triangulation
