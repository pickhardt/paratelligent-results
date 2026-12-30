import MomentReference

/-! # The three quadratic reference densities

The two derivative terms acquire a factor of the radial defect squared
in the orthonormal frame. This cancels the denominator of hyperbolic
area, leaving four times the Euclidean Jacobian. The scalar term retains
the full hyperbolic weight. -/
namespace Bolza.Moment
open Cub.Trace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000
attribute [local irreducible] reg

theorem defect_ne (x y : ℝ) (hx : (x,y) ∈ Triangle.rect) : defect x y ≠ 0 := by
  have h : Triangle.chart Triangle.P Triangle.Q (x,y) ∈
      Triangle.triangle Triangle.P Triangle.Q := by
    rw [← Triangle.valid.image]
    exact ⟨_, hx, rfl⟩
  exact (sub_pos.mpr h.2.2.2.1).ne'

private theorem area_scale (x y : ℝ) (hd : defect x y ≠ 0) :
    area x y * 96 * defect x y ^ 2 = weight x y * 4 := by
  change Triangle.jac Triangle.P Triangle.Q (x,y) * (4 / defect x y ^ 2) *
    96 * defect x y ^ 2 = 96 * Triangle.jac Triangle.P Triangle.Q (x,y) * 4
  field_simp
  ring

private theorem sum_frame {n : ℕ} (v : Fin n → ℂ) (a b : ℝ) :
    (∑ i, ‖(a : ℂ) * v i / (b : ℂ)‖ ^ 2) = a^2 * (∑ i, ‖v i‖^2) / b^2 := by
  simp only [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,div_pow,
    mul_pow,sq_abs,← Finset.sum_div,← Finset.mul_sum]

theorem ref_energy (r : TrialIntegrals) (x y : ℝ) (hd : defect x y ≠ 0) :
    area x y * 96 * (reference r x y).energy =
      weight x y * (2 * meanMu x y * firstEnergy x y / 3) / (r.q^2*r.f^2) := by
  simp only [State.energy,reference,sum_frame,firstEnergy]
  have h := area_scale x y hd
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination (2 * meanMu x y * (∑ i, ‖grad x y i‖^2) /
    3 * (r.q^2)⁻¹ * (r.f^2)⁻¹) * h

theorem ref_pair (r : TrialIntegrals) (x y : ℝ) (hd : defect x y ≠ 0) :
    area x y * 96 * (reference r x y).pairEnergy =
      weight x y * Cub.Trace.pairEnergy x y / (2*r.h^2) := by
  simp only [State.pairEnergy,reference,sum_frame,Cub.Trace.pairEnergy]
  have h := area_scale x y hd
  simp only [div_eq_mul_inv,mul_inv_rev]
  linear_combination ((∑ i, ‖corr x y i‖^2) / 2 * (r.h^2)⁻¹) * h

theorem ref_scalar (r : TrialIntegrals) (x y : ℝ) :
    area x y * 96 * (reference r x y).scalar =
      96 * area x y * (meanMu x y * (∑ i, (T x y i)^2) / 3) / (r.q^2*r.f^2) := by
  simp only [State.scalar,reference,div_pow,← Finset.sum_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms defect_ne
#print axioms ref_energy
#print axioms ref_pair
#print axioms ref_scalar
end
end Bolza.Moment
