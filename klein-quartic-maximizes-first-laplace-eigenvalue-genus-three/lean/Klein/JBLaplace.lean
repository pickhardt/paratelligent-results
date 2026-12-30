import JBMon

/-! The ordinary and hyperbolic Laplacians on the two reflected
monomials. The proof uses the jet product rule at the origin as
well as away from it. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset KDensity Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000

namespace Jet
def traceD (f : Jet) := f.second false false + f.second true true

theorem grow (z : ℂ) (k : ℕ) :
    (mon z (k+1) 0).traceD = (mon z k 0).traceD * z := by
  change traceD (times (mon z k 0) z direction) = _
  have h : (mon z k 0).first false + Complex.I * (mon z k 0).first true = 0 := by
    rw [anti]; simp
  simp only [traceD,times,direction,if_true,Bool.false_eq_true,if_false]
  linear_combination 2*h

theorem reflect (z : ℂ) (k l : ℕ) :
    (mon z k (l+1)).traceD = (mon z k l).traceD * conj z +
    4 * k * (z^(k-1) * conj z^l) := by
  change traceD (times (mon z k l) (conj z) (fun i => conj (direction i))) = _
  simp only [traceD,times,direction,if_true,Bool.false_eq_true,if_false,
    map_one,Complex.conj_I]
  linear_combination 2 * hol z k l

theorem trace_mon (z : ℂ) (k l : ℕ) :
    (mon z k l).traceD = 4 * k * l * (z^(k-1) * conj z^(l-1)) := by
  induction l with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul]
    induction k with
    | zero => simp [traceD,mon,append,start]
    | succ k ih => rw [grow, ih,zero_mul]
  | succ l ih =>
    rw [reflect,ih]
    cases l with
    | zero => simp
    | succ l =>
      simp only [Nat.succ_sub_one,pow_succ,Nat.cast_add,Nat.cast_one]
      ring

def op (r : ℝ) (f : Jet) :=
  -((1-(r:ℂ))^2/4) * traceD f - (ell:ℂ) * f.value

theorem start_op (z : ℂ) (k l : ℕ) (h : k=0 ∨ l=0) :
    op (‖z‖^2) (mon z k l) = -(ell:ℂ) * (z^k * conj z^l) := by
  rw [op,trace_mon,val]
  rcases h with h|h <;> simp [h]

theorem mon_pow (z : ℂ) (u v n : ℕ) :
    z^(u+n)*conj z^(v+n) = (z^u * conj z^v) * ((‖z‖^2:ℝ):ℂ)^n := by
  rw [pow_add,pow_add,mul_mul_mul_comm,← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem mon_op (z : ℂ) (u v n : ℕ) (h : u=0 ∨ v=0) :
    op (‖z‖^2) (mon z (u+(n+1)) (v+(n+1))) =
      -(1-((‖z‖^2:ℝ):ℂ))^2 * (Column.k (u+v) (n+1):ℂ) *
        (((‖z‖^2:ℝ):ℂ)^n * (z^u * conj z^v)) -
      ell * (((‖z‖^2:ℝ):ℂ)^(n+1) * (z^u * conj z^v)) := by
  rw [op,trace_mon,val,show u+(n+1)-1 = u+n by omega,show v+(n+1)-1 = v+n by omega,
    mon_pow,mon_pow,Column.k]
  push_cast
  rcases h with h|h <;> rw [h] <;> push_cast <;> ring

#print axioms trace_mon
#print axioms mon_op
end Jet
end
end Klein.Stability.Tiles
