import WCouplingAxes
import WExpansion
import EighteenLinked

/-! # Pointwise contraction in one correction row -/
namespace Bolza.Moment.Cross
open Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 19000

private theorem delta (m n A B : ℂ) (k : ℝ) :
    Correct.V m (star A) (k • star B) - Correct.V n (star A) (k • star B) =
      -2 * ((m-n)*A*(k • B)).re := by
  have e (q : ℂ) : Correct.V q (star A) (k • star B) =
      -2 * (q*A*(k • B)).re := by
    have k' : k • star B = star (k • B) := by simp only [star_smul,star_trivial]
    rw [Correct.V,k',← Complex.star_def,← star_mul',← star_mul',Complex.star_def,
      Complex.conj_re]
  rw [e,e,sub_mul,sub_mul,Complex.sub_re]
  ring

theorem point (s : State) (v w : First.V) (t : ℝ) (j : Fin 3) :
    Correct.V (combine v w s.minus / (t:ℂ)) (star (s.g j))
      ((-gamma*(w j/t)) • star (aux s j)) -
    Correct.V (combine v (-w) s.minus / (t:ℂ)) (star (s.g j))
      ((-gamma*(w j/t)) • star (aux s j)) =
      ∑ i, ((2*w i/t)*(-gamma*(w j/t))) * term s i j := by
  rw [delta,combine,combine,← sub_div,← Finset.sum_sub_distrib,Finset.sum_div,
    Finset.sum_mul,Finset.sum_mul,Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e (a b c : ℂ) (u r z : ℝ) :
      ((((u:ℂ) - (r:ℂ)*Complex.I) * a - ((↑(-u):ℂ) - (r:ℂ)*Complex.I) * a) /
        (t:ℂ)) * b * (z • c) = (((2*u/t)*z : ℝ):ℂ) * (a*b*c) := by
    simp only [Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.ofReal_inv,div_eq_mul_inv]
    ring
  simp only [Pi.neg_apply,e,Complex.re_ofReal_mul,term,variation]
  ring

#print axioms point
end
end Bolza.Moment.Cross
