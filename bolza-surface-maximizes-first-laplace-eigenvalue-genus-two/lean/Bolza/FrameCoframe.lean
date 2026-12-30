import RealConformal

/-! A holomorphic coframe on each standard chart. In the affine chart
use dx/y. In the reciprocal chart use x dx/y = −du/v. Although the
unit-frame coefficient may jump, its length is a smooth scalar.
The ratio of the other form to the selected coframe is the chart's
first coordinate, including at the ramification points. -/
namespace Bolza.Geo
open PeriodSym.Curve Quintic Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 6500

namespace ChartFrame
def index (r : Bool) : Fin 2 := if r then 1 else 0
def other (r : Bool) : Fin 2 := if r then 0 else 1

theorem affine (ρ : Point → ℝ) (p : Affine) :
    rawOmega ρ 1 (some p) = p.x * rawOmega ρ 0 (some p) := by
  by_cases hy : p.y = 0
  · rw [(rawOmega_branch ρ 1 p hy).1,(rawOmega_branch ρ 0 p hy).1]
    change p.x ^ (1:ℕ) * 2 / _ / _ = p.x * (p.x ^ (0:ℕ) * 2 / _ / _)
    rw [pow_one,pow_zero,one_mul,← mul_div_assoc,← mul_div_assoc]
  · have hp : P p.x ≠ 0 := by rw [← p.equation]; exact pow_ne_zero _ hy
    rw [rawOmega_regular ρ 1 (some p) hp,rawOmega_regular ρ 0 (some p) hp]
    change p.x ^ (1:ℕ) / _ / _ = p.x * (p.x ^ (0:ℕ) / _ / _)
    rw [pow_one,pow_zero,← mul_div_assoc,← mul_div_assoc,mul_one]

theorem affine_ne {ρ : Point → ℝ} (d : Density ρ) (p : Affine) :
    rawOmega ρ 0 (some p) ≠ 0 := by
  have h := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (d.positive (some p))).ne'
  by_cases hy : p.y = 0
  · obtain ⟨e,hn⟩ := rawOmega_branch ρ 0 p hy
    rw [e]
    exact div_ne_zero (div_ne_zero (mul_ne_zero (by simp) (by norm_num)) hn) h
  · have hp : P p.x ≠ 0 := by rw [← p.equation]; exact pow_ne_zero _ hy
    rw [rawOmega_regular ρ 0 (some p) hp]
    exact div_ne_zero (div_ne_zero (by simp) hy) h

theorem ratio (ρ : Point → ℝ) {r : Bool} {p : Point} {z : Coord} (h : Coordinates r p z) :
    rawOmega ρ (other r) p = z.1 * rawOmega ρ (index r) p := by
  cases h with
  | base p => exact affine ρ p
  | pole => exact (rawOmega_infinity ρ).1.trans (zero_mul _).symm
  | other p hp =>
    change rawOmega ρ 0 (some p) = (1 / p.x) * rawOmega ρ 1 (some p)
    rw [affine,one_div,inv_mul_cancel_left₀ hp]

theorem nonzero {ρ : Point → ℝ} (d : Density ρ) {r : Bool} {p : Point} {z : Coord}
    (h : Coordinates r p z) : rawOmega ρ (index r) p ≠ 0 := by
  cases h with
  | base p => exact affine_ne d p
  | pole =>
    change rawOmega ρ 1 none ≠ 0
    rw [(rawOmega_infinity ρ).2]
    exact div_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (d.positive none)).ne')
  | other p hp =>
    change rawOmega ρ 1 (some p) ≠ 0
    rw [affine]
    exact mul_ne_zero hp (affine_ne d p)

theorem coords (g : CurveGerm) :
    ∀ᶠ z in 𝓝 g.t, Coordinates g.reciprocal (g.point z) (g.x z, g.y z) := by
  filter_upwards [g.equation] with z e
  cases k : g.reciprocal
  · simp only [k,Bool.false_eq_true,↓reduceIte] at e
    simpa only [CurveGerm.point,k,Bool.false_eq_true,↓reduceIte] using
      basePoint_finite (g.x z,g.y z) e
  · simp only [k,↓reduceIte] at e
    simpa only [CurveGerm.point,k,↓reduceIte] using basePoint_infinite (g.x z,g.y z) e

#print axioms ratio
#print axioms nonzero
#print axioms coords
end ChartFrame
end
end Bolza.Geo
