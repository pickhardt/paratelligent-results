import QuadSpectral
import QuadMono

/-!
# Signs outside the trace windows

The spectral polynomials are nonnegative on the entire positive half-line.
For the geometric terms we translate the variable by the exact squared
cutoff and test the negative of the translated polynomial.
-/
namespace Klein.Quad
open Real
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

theorem spectral_nonneg {p : Poly} {D : ℤ} {x : ℝ}
    (hD : 0 < D) (hp : Signs.check 12 p = true) (hx : 1/4 ≤ x) :
    0 ≤ spectral p D x := by
  have ht : 0 ≤ 25/16*(x-1/4) := mul_nonneg (by norm_num) (sub_nonneg.mpr hx)
  exact div_nonneg (div_nonneg (pos hp ht) (by exact_mod_cast hD.le)) (exp_pos _).le

theorem weight_nonpos {g : Poly} {D c : ℤ} {r x : ℝ}
    (hD : 0 < D) (hr : 0 < r) (hc : (c:ℝ) / S = 16/25*r^2)
    (ok : Signs.check 10 (compose [c,S] (sc (-1) g)) = true) (hx : r ≤ x) :
    weight g D x ≤ 0 := by
  have ht : 0 < x := hr.trans_le hx
  have hz : 0 ≤ 16/25*x^2 - 16/25*r^2 := by nlinarith
  have h := composeSign ok hz
  have e : ev [c,S] (16/25*x^2 - 16/25*r^2) / S = 16/25*x^2 := by
    simp only [ev,mul_zero,add_zero]
    rw [add_div,hc]
    have hs := sPos
    field_simp
    ring
  rw [e,evalSc] at h
  have hn : ev g (16/25*x^2) ≤ 0 := by simpa using h
  unfold weight
  apply div_nonpos_of_nonpos_of_nonneg _ (sinh_nonneg_iff.mpr (by positivity))
  apply div_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (div_nonpos_of_nonpos_of_nonneg hn (by exact_mod_cast hD.le))

theorem past409 (x : ℝ) (hx : 4.09 ≤ x) : weight g409 gD409 x ≤ 0 :=
  weight_nonpos (c:=10705984000000000) (by decide) (by norm_num)
    (by norm_num [S]) (by decide +kernel) hx

theorem past412 (x : ℝ) (hx : 4.12 ≤ x) : weight g412 gD412 x ≤ 0 :=
  weight_nonpos (c:=10863616000000000) (by decide) (by norm_num)
    (by norm_num [S]) (by decide +kernel) hx

theorem past419 (x : ℝ) (hx : 4.19 ≤ x) : weight g419 gD419 x ≤ 0 :=
  weight_nonpos (c:=11235904000000000) (by decide) (by norm_num)
    (by norm_num [S]) (by decide +kernel) hx

theorem positive409 (x : ℝ) (hx : G ≤ x) : 0 ≤ spectral p409 D409 x :=
  spectral_nonneg (by decide) (by decide +kernel) (le_trans (by norm_num [G]) hx)

theorem positive412 (x : ℝ) (hx : G ≤ x) : 0 ≤ spectral p412 D412 x :=
  spectral_nonneg (by decide) (by decide +kernel) (le_trans (by norm_num [G]) hx)

theorem positive419 (x : ℝ) (hx : G ≤ x) : 0 ≤ spectral p419 D419 x :=
  spectral_nonneg (by decide) (by decide +kernel) (le_trans (by norm_num [G]) hx)

#print axioms past409
#print axioms past412
#print axioms past419
#print axioms positive409
#print axioms positive412
#print axioms positive419
end Klein.Quad
