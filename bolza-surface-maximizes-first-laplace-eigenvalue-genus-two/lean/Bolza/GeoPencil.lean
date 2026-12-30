import GeoProductsUniform
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! On the Bolza curve the two monic differentials are dx/y and
x dx/y. Evaluate a linear combination of their three products over
x = 2, 3, 4. The resulting second difference isolates the quadratic
coefficient. Riemann–Roch then supplies surjectivity. -/
namespace Bolza.GeoProducts
open PeriodSym.Curve
noncomputable section
set_option maxHeartbeats 850000

structure RiemannRoch (Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] where
  rank : Module.finrank ℂ Q = 3
  eval : Affine → Q →ₗ[ℂ] ℂ
  product : Fin 2 → Fin 2 → Q
  multiply : ∀ p : Affine, P p.x ≠ 0 → ∀ i j,
    eval p (product i j) = (p.x^i.val / p.y) * (p.x^j.val / p.y)

namespace RiemannRoch
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (a : RiemannRoch Q)

def synth : (Fin 3 → ℂ) →ₗ[ℂ] Q where
  toFun v := v 0 • a.product 0 0 + v 1 • a.product 0 1 + v 2 • a.product 1 1
  map_add' v w := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' t v := by simp [mul_smul,smul_add]

theorem eval_synth (v : Fin 3 → ℂ) (p : Affine) (hp : P p.x ≠ 0) :
    a.eval p (a.synth v) = (v 0+p.x*v 1+p.x^2*v 2)/P p.x := by
  change a.eval p (_ + _ + _) = _
  rw [map_add,map_add,map_smul,map_smul,map_smul,a.multiply p hp,a.multiply p hp,a.multiply p hp]
  simp only [div_mul_div_comm,← sq p.y,p.equation,smul_eq_mul]
  norm_num
  ring

private theorem affine (z : ℂ) (hz : P z ≠ 0) : ∃ p : Affine, p.x = z := by
  have h : Complex.exp (Complex.log (P z) / 2)^2 = P z := by
    rw [sq,← Complex.exp_add,add_halves,Complex.exp_log hz]
  exact ⟨⟨z,_,h⟩,rfl⟩

theorem injective : Function.Injective a.synth := by
  intro v w eq
  have atX (z : ℂ) (hz : P z ≠ 0) :
      v 0+z*v 1+z^2*v 2 = w 0+z*w 1+z^2*w 2 := by
    obtain ⟨p,h⟩ := affine z hz
    have hp : P p.x ≠ 0 := by rw [h]; exact hz
    have e := congrArg (a.eval p) eq
    rw [a.eval_synth v p hp,a.eval_synth w p hp,h] at e
    exact (div_left_inj' hz).mp e
  have e2 := atX 2 (by norm_num [P])
  have e3 := atX 3 (by norm_num [P])
  have e4 := atX 4 (by norm_num [P])
  funext i
  fin_cases i
  · change v 0 = w 0
    linear_combination 6*e2 - 8*e3 + 3*e4
  · change v 1 = w 1
    linear_combination -7*e2/2 + 6*e3 - 5*e4/2
  · change v 2 = w 2
    linear_combination e2/2 - e3 + e4/2

def pencil : Pencil Q := by
  letI : FiniteDimensional ℂ Q := FiniteDimensional.of_finrank_pos (by rw [a.rank]; decide)
  exact (LinearMap.linearEquivOfInjective a.synth a.injective (by
    rw [Module.finrank_pi,Fintype.card_fin,a.rank])).symm

theorem eval_pencil (q : Q) (p : Affine) (hp : P p.x ≠ 0) :
    a.pencil.eval p.x q = a.eval p q := by
  have h : a.synth (a.pencil q) = q := a.pencil.symm_apply_apply q
  exact (a.eval_synth (a.pencil q) p hp).symm.trans (congrArg (a.eval p) h)

#print axioms pencil
#print axioms eval_pencil
end RiemannRoch
end
end Bolza.GeoProducts
