import GeoReferencePair
import GeoBilinearForms

/-! Integrate in the x coordinate. The two sheets have opposite
monic coefficients and give equal Hermitian densities. -/
namespace Bolza.Geo
open PC PeriodHodge MeasureTheory
open Complex (I)
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

def sheet (x : ℂ) := (x^5-x) ^ (1/2:ℂ)

theorem sheet_sq (x : ℂ) : sheet x ^ 2 = x^5 - x := by
  rw [sheet, ← Complex.cpow_nat_mul, show ((2:ℕ):ℂ) * (1/2:ℂ) = 1 by norm_num, Complex.cpow_one]

def twoSheets (f g : Bilinear.Diff) : ℂ :=
  ∫ x : ℂ, f x (sheet x) * conj (g x (sheet x)) +
    f x (-sheet x) * conj (g x (-sheet x))

theorem sheet_value (x y : ℂ) (e : y^2 = x^5-x) (i j : ℕ) :
    Bilinear.monic i x y * conj (Bilinear.monic j x y) =
      x^i * conj (x^j) * (PeriodNorm.reference x : ℂ) := by
  have h := congrArg norm e
  rw [norm_pow] at h
  rw [Bilinear.monic,Bilinear.monic,map_div₀,div_mul_div_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,h,div_eq_mul_inv,PeriodNorm.reference,Complex.ofReal_inv]

theorem double_integral (i j : Fin 2) :
    twoSheets (Bilinear.monic i.val) (Bilinear.monic j.val) =
    2 * (∫ x : ℂ, x^i.val * conj (x^j.val) * (PeriodNorm.reference x : ℂ)) := by
  rw [twoSheets,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [sheet_value x _ (sheet_sq x),sheet_value x _ (by rw [neg_sq,sheet_sq]),two_mul]

theorem monic_normalization (i j : Fin 2) :
    factor * (-2 * I * twoSheets (Bilinear.monic i.val) (Bilinear.monic j.val)) =
      if i=j then (normalization:ℂ) else 0 := by
  change _ = if i = j then (PeriodNorm.normOnPlane:ℂ) else 0
  rw [PeriodNorm.normOnPlane_eq, ← PeriodNorm.gram_eq,double_integral,factor,PeriodNorm.gram]
  push_cast
  have h : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

#print axioms monic_normalization
end
end Bolza.Geo
