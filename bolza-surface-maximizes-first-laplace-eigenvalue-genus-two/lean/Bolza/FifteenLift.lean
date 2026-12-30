import FifteenSphereDefs
import FifteenFrame

/-! # Pointwise conversion from brackets to densities

The pair of unit-frame coefficients has squared length U. Dividing
by its length gives a lift of the canonical map to the unit sphere.
The degree-two area factor is included in rho. -/
namespace Bolza.Crossing
open MeasureTheory Finset
noncomputable section
set_option maxHeartbeats 1800000

theorem homogeneous (D : ℕ) (c : ℕ → ℂ) (t u v : ℂ) :
    form D c (t*u) (t*v) = t^D * form D c u v := by
  unfold form
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have he : t^(D-i)*t^i = t^D := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hi))]
  unfold mono
  rw [mul_pow, mul_pow, ← he]
  ring

namespace JetPair
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} (P : JetPair ν)

def direction (i : Fin 2) (x : Ω) := P.u i 0 x / (Real.sqrt (P.U x) : ℂ)
def rho (x : Ω) := ‖B 1 P.u 0 1 x‖^2 / (2*(P.U x)^2)

theorem lift_unit (h : ∀ x, 0 < P.U x) (x : Ω) :
    ‖P.direction 0 x‖^2 + ‖P.direction 1 x‖^2 = 1 := by
  simp only [direction, norm_div, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (h x).le, ← add_div]
  exact div_self (h x).ne'

theorem norm_homogeneous (D : ℕ) (c : ℕ → ℂ) (x : Ω) (h : 0 < P.U x) :
    ‖form D c (P.u 0 0 x) (P.u 1 0 x)‖^2 =
      P.U x ^ D * ‖form D c (P.direction 0 x) (P.direction 1 x)‖^2 := by
  have e (i : Fin 2) : (Real.sqrt (P.U x):ℂ) * P.direction i x = P.u i 0 x :=
    mul_div_cancel₀ _ (by exact_mod_cast (Real.sqrt_pos.mpr h).ne')
  have eq := homogeneous D c (Real.sqrt (P.U x)) (P.direction 0 x) (P.direction 1 x)
  rw [e, e] at eq
  rw [eq, norm_mul, norm_pow, mul_pow, ← pow_mul, Nat.mul_comm D, pow_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h.le]

theorem convert_point (D : ℕ) (c : ℕ → ℂ) (x : Ω) (h : 0 < P.U x)
    (e : 2 * B (D+1) P.u 0 1 x =
      B 1 P.u 0 1 x * form D c (P.u 0 0 x) (P.u 1 0 x)) :
    P.U x^(D+2) * (P.rho x * ‖form D c (P.direction 0 x) (P.direction 1 x)‖^2) =
      2 * ‖B (D+1) P.u 0 1 x‖^2 := by
  have b := congrArg (fun z : ℂ => ‖z‖^2) e
  simp only [norm_mul, Complex.norm_ofNat, mul_pow, P.norm_homogeneous D c x h] at b
  rw [rho, pow_add]
  field_simp
  linear_combination -(P.U x)^2 * b

theorem convert_integral (D : ℕ) (c : ℕ → ℂ) {R : ℝ} (hr : R ≠ 0)
    (hu : ∀ x, 0 < P.U x) (hw : ∀ x, P.w (D+1) x = 1)
    (e : ∀ᵐ x ∂ν, 2 * B (D+1) P.u 0 1 x =
      B 1 P.u 0 1 x * form D c (P.u 0 0 x) (P.u 1 0 x)) :
    let p := fun x => ((D:ℝ)+1)/R^2 * ‖form D c (P.direction 0 x) (P.direction 1 x)‖^2
    Integrable (fun x => P.U x^(D+2) * (P.rho x * p x)) ν ∧
      R^2 * (∫ x, P.U x^(D+2) * (P.rho x * p x) ∂ν) =
        2 * ((D:ℝ)+1) * (Real.sqrt (P.mass (D+1) 0 1))^2 := by
  intro p
  have eq : (fun x => P.U x^(D+2) * (P.rho x * p x)) =ᵐ[ν]
      fun x => (2 * (((D:ℝ)+1)/R^2)) * (P.w (D+1) x * ‖B (D+1) P.u 0 1 x‖^2) := by
    filter_upwards [e] with x hx
    dsimp only [p]
    rw [hw, one_mul]
    linear_combination (((D:ℝ)+1)/R^2) * P.convert_point D c x (hu x) hx
  refine ⟨((P.integrable (D+1) 0 1).const_mul _).congr eq.symm,?_⟩
  rw [integral_congr_ae eq, integral_const_mul, Real.sq_sqrt (P.mass_nonneg ..)]
  unfold mass
  field_simp

#print axioms convert_integral
end JetPair
end
end Bolza.Crossing
