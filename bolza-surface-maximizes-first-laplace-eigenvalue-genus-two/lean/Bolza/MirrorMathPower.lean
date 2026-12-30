import MirrorMathAnalytic
import MirrorComputeSeries

/-! The rational transition map and its power series. A geometric
expansion of its denominator suffices on the four closed disks. -/
namespace Bolza.Mirror
noncomputable section
open Finset
set_option maxHeartbeats 2200000

def denom (j : ℕ) (z : ℂ) := 1 + (p:ℂ) * (center j + z)
def chart (j : ℕ) (z : ℂ) := ((p:ℂ) + (center j + z)) / denom j z

theorem Rep.mul {a b : ℕ → ℂ} {f g : ℂ → ℂ} (h : Rep a f) (t : Rep b g) :
    Rep (mulSeries a b) (fun z => f z * g z) := by
  intro z hz
  obtain ⟨s,u⟩ := h z hz
  obtain ⟨s',v⟩ := t z hz
  have he (n : ℕ) : mulSeries a b n * z^n =
      ∑ k ∈ range (n+1), (a k*z^k)*(b (n-k)*z^(n-k)) := by
    unfold mulSeries
    rw [sum_mul]
    apply sum_congr rfl
    intro k hk
    rw [mul_mul_mul_comm (a k) (z^k), ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.mp hk))]
  simp only [he]
  have s'' := summable_norm_sum_mul_range_of_summable_norm s s'
  refine ⟨s'', ?_⟩
  rw [← u.tsum_eq, ← v.tsum_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm s s']
  exact s''.of_norm.hasSum

private theorem parameter_bounds : 0.36455 ≤ p ∧ p ≤ 0.36458 := by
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

private theorem norm_p : ‖(p:ℂ)‖ ≤ (37:ℝ)/100 := by
  obtain ⟨l,h⟩ := parameter_bounds
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ p)]
  linarith

theorem center_norm (j : ℕ) (hj : j < 4) : ‖center j‖ ≤ 28/100 := by
  unfold center
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have h : (8*j+4:ℕ) ≤ 28 := by omega
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

private theorem arg_le (j : ℕ) (hj : j < 4) {z : ℂ} (hz : ‖z‖ ≤ 66/100) :
    ‖center j + z‖ ≤ 94/100 := by
  linarith [norm_add_le (center j) z, center_norm j hj]

theorem denom_ge (j : ℕ) (hj : j < 4) {z : ℂ} (hz : ‖z‖ ≤ 66/100) :
    0.65 ≤ ‖denom j z‖ := by
  have h := norm_sub_norm_le (1:ℂ) (-((p:ℂ)*(center j + z)))
  rw [sub_neg_eq_add,norm_one,norm_neg,norm_mul] at h
  unfold denom
  linarith [mul_le_mul norm_p (arg_le j hj hz) (norm_nonneg _) (by norm_num)]

theorem chart_le (j : ℕ) (hj : j < 4) {z : ℂ} (hz : ‖z‖ ≤ 65/100) :
    ‖chart j z‖ ≤ 1 := by
  have hr : ‖z‖ ≤ 66/100 := by linarith
  have hn : 0 < ‖denom j z‖ := lt_of_lt_of_le (by norm_num) (denom_ge j hj hr)
  have e (w : ℂ) : ‖1+(p:ℂ)*w‖^2 - ‖(p:ℂ)+w‖^2 = (1-p^2)*(1-‖w‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im]
    ring
  have k : 0 ≤ 1 - p^2 := by
    obtain ⟨l,h⟩ := parameter_bounds
    nlinarith
  have t : 0 ≤ 1 - ‖center j+z‖^2 := by
    nlinarith [arg_le j hj hr, norm_nonneg (center j+z)]
  rw [chart,norm_div,div_le_iff₀ hn, one_mul]
  apply le_of_sq_le_sq _ hn.le
  rw [← sub_nonneg,denom,e]
  exact mul_nonneg k t

theorem unit_rep (j : ℕ) (hj : j < 4) : Rep (unitSeries j) (fun z => (denom j z)⁻¹) := by
  intro z hz
  let d := 1+(p:ℂ)*center j
  have hge : 0.65 ≤ ‖d‖ := by
    simpa only [denom,add_zero] using denom_ge j hj (z:=0) (by norm_num)
  have hd : d ≠ 0 := norm_pos_iff.mp (by linarith)
  let q := -((p:ℂ)*d⁻¹)*z
  have hq : ‖q‖ < 1 := by
    have hi : ‖d‖⁻¹ ≤ (0.65:ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
    simp only [q,norm_mul,norm_neg,norm_inv]
    apply lt_of_le_of_lt (mul_le_mul (mul_le_mul norm_p hi (by positivity) (by norm_num))
      hz (norm_nonneg _) (by positivity))
    norm_num
  have he : d⁻¹ * (1-q)⁻¹ = (denom j z)⁻¹ := by
    have hq' : (1-q)*d = denom j z := by
      dsimp only [q]
      rw [sub_mul,one_mul,mul_right_comm _ z d,neg_mul, mul_assoc,
        inv_mul_cancel₀ hd,mul_one,neg_mul,sub_neg_eq_add]
      dsimp only [denom,d]
      ring
    rw [← mul_inv_rev,hq']
  have hs := (hasSum_geometric_of_norm_lt_one hq).mul_left d⁻¹
  rw [he] at hs
  have hg : HasSum (fun k => unitSeries j k * z^k) (denom j z)⁻¹ := by
    simpa only [unitSeries,d,q,mul_pow,mul_assoc] using hs
  exact ⟨hg.summable.norm,hg⟩

theorem disk_rep (j : ℕ) (hj : j < 4) : Rep (disk j) (chart j) := by
  have h := unit_rep j hj
  have e : chart j = (fun z => ((p:ℂ)+center j)*(denom j z)⁻¹ + z*(denom j z)⁻¹) := by
    ext1 z
    unfold chart
    rw [div_eq_mul_inv,← add_assoc,add_mul]
  rw [e]
  exact (h.scale ((p:ℂ) + center j)).add h.shift

theorem power_rep (j : ℕ) (hj : j < 4) (n : ℕ) :
    Rep (power j n) (fun z => chart j z ^ n) := by
  induction n with
  | zero =>
    intro z hz
    have g : HasSum (fun k => power j 0 k * z^k) (chart j z ^ 0) := by
      rw [pow_zero]
      apply (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun
      intro k
      by_cases h : k = 0 <;> simp [power,h]
    exact ⟨g.summable.norm,g⟩
  | succ n ih =>
    simp only [power,pow_succ]
    exact ih.mul (disk_rep j hj)

theorem power_bound (j : ℕ) (hj : j < 4) (n k : ℕ) : ‖power j n k‖ ≤ (100/65:ℝ)^k := by
  simpa using (power_rep j hj n).cauchy (M:=1) (fun z hz => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (chart_le j hj hz)) k

#print axioms power_bound
end
end Bolza.Mirror
