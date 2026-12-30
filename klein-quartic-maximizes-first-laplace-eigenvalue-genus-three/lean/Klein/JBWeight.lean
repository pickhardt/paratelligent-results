import JBPolar
/-! Recover the radial coefficients in hyperbolic units.
One zero coefficient beyond the radial cutoff accounts exactly
for the factor 1-r² on both Wirtinger derivatives. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset KDensity Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000

def scaleW (e : ℤ) (r : ℝ) := if e=0 then (1:ℝ) else 1-r^2

theorem recover (e : ℤ) (i : ℕ) (r : ℝ) :
    R e i r = ∑ a ∈ range 51,
      coeff (mdeg i) a * (scaleW e r * (mult e i a * r^exponent e i a)) := by
  let T (a : ℕ) := (mult e i a:ℝ) * KDensity.radial (mdeg i) a * r^exponent e i a
  have zero : T 51 = 0 := by simp [T,KDensity.radial]
  have id (a : ℕ) (ha : a ∈ range 51) :
      coeff (mdeg i) a * (scaleW e r * (mult e i a * r^exponent e i a)) = T a * scaleW e r := by
    simp only [T,KDensity.radial,if_pos (mem_range.mp ha),coeff]
    ring
  rw [sum_congr rfl id,← sum_mul]
  by_cases he : e=0
  · unfold R
    rw [show 52=51+1 by rfl,sum_range_succ]
    change (∑ a ∈ range 51, _) + _ = _
    simp only [localCoeff,he,or_true,true_or,if_true,scaleW,mul_one]
    simp only [T,he, KDensity.radial,lt_self_iff_false,if_false,mul_zero,zero_mul,add_zero]
  let U (a : ℕ) := if a=0 then 0 else T (a-1)*r^2
  have f (a : ℕ) :
      localCoeff e i a * r^exponent e i a = T a-U a := by
    cases a with
    | zero => simp [U,T,localCoeff]
    | succ n =>
      simp only [U,T,localCoeff,Nat.succ_ne_zero,he,or_self,if_false,Nat.succ_sub_one,sub_mul]
      by_cases h : mult e i n = 0
      · simp [h]
      have v : 1 ≤ mdeg i + 2*n := by
        by_contra! hn
        have hm : mdeg i = 0 := by omega
        have hi : freqZ i = 0 := Int.natAbs_eq_zero.mp hm
        exact h (by simp [mult,he,hi,hm,show n=0 by omega])
      rw [mul_assoc _ (r^exponent e i n),← pow_add,
        show exponent e i n + 2 = exponent e i (n+1) by simp only [exponent,if_neg he]; omega]
  have aux : (∑ a ∈ range 52, U a) = (∑ a ∈ range 51, T a) * r^2 := by
    rw [show 52=51+1 by rfl,sum_range_succ',sum_mul]
    simp [U]
  unfold R
  rw [sum_congr rfl (fun a _ => f a),sum_sub_distrib,aux,show 52=51+1 by rfl,
    sum_range_succ,zero,add_zero,scaleW,if_neg he]
  ring

#print axioms recover
end
end Klein.Stability.Tiles
