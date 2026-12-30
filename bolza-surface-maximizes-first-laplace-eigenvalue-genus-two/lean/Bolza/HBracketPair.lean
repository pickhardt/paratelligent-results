import HContraction

/-! # The direct and exchanged bracket pairings

The direct pairing is the squared norm in the weighted frame.
Exchanging the two entries in the second bracket contributes
the parity sign of its order.
-/
namespace Bolza.Crossing
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

def bracketPair (P : JetPair μ) (i : ℕ) (a b c d : Fin 2) : ℝ :=
  factor i ^ 2 * ∫ x, P.w i x * ((B i P.u a b x) * star (B i P.u c d x)).re ∂μ

theorem bracket_direct (P : JetPair μ) (i : ℕ) :
    (∑ a, ∑ b, bracketPair P i a b a b) = totalBracket P i := by
  simp only [bracketPair,totalBracket,JetPair.mass,Finset.mul_sum,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]

private theorem parity_complex (i : ℕ) : (-1:ℂ)^i = ((eps i : ℝ) : ℂ) := by
  have h : (-1:ℂ)^i = (-1:ℂ)^(i%2) := by
    conv_lhs => rw [← Nat.mod_add_div i 2,pow_add,pow_mul]
    simp
  rw [h,eps]
  rcases (show i%2 = 0 ∨ i%2 = 1 by omega) with e|e <;> simp [e]

theorem bracket_swap (P : JetPair μ) (i : ℕ) (a b : Fin 2) :
    bracketPair P i a b b a = (eps i : ℝ) * bracketPair P i a b a b := by
  rw [bracketPair,bracketPair,mul_left_comm (eps i : ℝ)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [B_swap i P.u a b x,parity_complex,star_mul',
    show star ((eps i : ℝ) : ℂ) = ((eps i : ℝ) : ℂ) from Complex.conj_ofReal _,
    mul_left_comm (B i P.u a b x),Complex.re_ofReal_mul,mul_left_comm (P.w i x)]

theorem bracket_exchanged (P : JetPair μ) (i : ℕ) :
    (∑ a, ∑ b, bracketPair P i a b b a) = (eps i : ℝ) * totalBracket P i := by
  rw [← bracket_direct]
  simp only [bracket_swap,Finset.mul_sum]

#print axioms bracket_direct
#print axioms bracket_exchanged
end
end Bolza.Crossing
