import PeriodColumns
import PeriodGraphMonic

/-! Signed Hodge mass of a linear combination of the two transported
monic differentials. The two second-kind directions contribute with
negative signs. Their weights are obtained from the residue pairings. -/
namespace Bolza.PC
open PeriodHodge
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

def hodgeMass (w : Cohom) : ℝ := (omega w (reflect w)).re

theorem hodgeMass_eq (w : Cohom) : hodgeMass w =
    ‖w.1 0‖^2 + ‖w.1 1‖^2 - (‖w.2 0‖^2 + ‖w.2 1‖^2) := by
  change ((w.1 0 * conj (w.1 0) + w.1 1 * conj (w.1 1)) -
    (conj (w.2 0)*w.2 0 + conj (w.2 1)*w.2 1)).re = _
  rw [mul_comm (conj (w.2 0)),mul_comm (conj (w.2 1))]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

namespace Monic
variable {S : ℝ} (m : Monic S)

theorem second_size (hs : 1.42812 ≤ S) : ‖(m.form 2).2 1‖^2 = 1 / S := by
  have hp : 0 < S := by linarith only [hs]
  rw [eq_div_iff hp.ne',mul_comm]
  have h := congrArg (fun x : ℝ => x^2) m.pairings.2
  norm_num [mul_pow,m.size] at h ⊢
  exact h

theorem third_size (hs : 1.42812 ≤ S) : ‖(m.form 3).2 0‖^2 = (1 / 9) / S := by
  have hp : 0 < S := by linarith only [hs]
  rw [eq_div_iff hp.ne',mul_comm]
  have h := congrArg (fun x : ℝ => x^2) m.pairings.1
  norm_num [mul_pow,m.size] at h ⊢
  exact h

private theorem distribute (a b u v z : ℂ) :
    ‖u * (a*z) + v * (b*z)‖^2 = ‖u*a + v*b‖^2 * ‖z‖^2 := by
  rw [← mul_assoc,← mul_assoc,← add_mul,norm_mul,mul_pow]

theorem column_mass (C : ℕ → ℕ → ℂ) (hs : 1.42812 ≤ S) (u v : ℂ) :
    hodgeMass (u • m.column C 0 + v • m.column C 1) =
      S * (‖u*C 0 0 + v*C 0 1‖^2 + ‖u*C 1 0 + v*C 1 1‖^2) -
      (‖u*C 2 0 + v*C 2 1‖^2 + ‖u*C 3 0 + v*C 3 1‖^2 / 9) / S := by
  rw [hodgeMass_eq]
  unfold column
  rw [m.zero,m.one,m.second,m.third]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Pi.single_apply,Fin.val_zero,Fin.val_one,
    Fin.zero_ne_one,(show (1:Fin 2) ≠ 0 by decide),ite_true,ite_false,mul_zero,add_zero,zero_add]
  rw [distribute,distribute,distribute,distribute,m.size,m.second_size hs,m.third_size hs]
  ring

#print axioms hodgeMass_eq
#print axioms second_size
#print axioms third_size
#print axioms column_mass
end Monic
end
end Bolza.PC
