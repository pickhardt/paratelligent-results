import CollarIntegral
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The sine test for a separating multicurve. The two functions are extended
by zero off their sides. Their means determine a mean-zero linear combination
with no cross terms in either quadratic form. -/
namespace Klein.Collar
open Real
set_option maxHeartbeats 1800000

noncomputable def deficit := ∫ x in (0:ℝ)..0.9, cos (π * x / 1.8) ^ 2 * cosh x

/-- A is area, M is squared L² mass, E is Dirichlet energy. Both estimates
come from the same upper bound on the normal Jacobian away from the cut locus. -/
structure Side (b q A M E : ℝ) : Prop where
  area : 2 * π * q ≤ A
  loss : A - M ≤ b * deficit
  energy : E ≤ (π/1.8)^2 * (b * deficit)

/-- Data for disjointly supported sine trials. Here a and c denote their
positive integrals. The last implication is the weak Rayleigh inequality. -/
def Cut (lam b q : ℝ) : Prop :=
  ∃ A M E A' M' E' a c : ℝ,
    Side b q A M E ∧ Side b q A' M' E' ∧ 0 < a ∧ 0 < c ∧
    ∀ x y : ℝ, x*a + y*c = 0 →
      lam * (x^2*M + y^2*M') ≤ x^2*E + y^2*E'

private theorem tube : sinh 0.9 ≤ 1.0266 := by
  have h : exp 0.9 ≤ 2.45961 := by
    refine le_trans (exp_bound' (by norm_num) (by norm_num) (show 0 < 8 by decide)) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have e : 0.4065 ≤ (exp 0.9)⁻¹ := by
    rw [← one_div,le_div_iff₀ (exp_pos _)]
    linarith only [h]
  rw [sinh_eq,exp_neg]
  linarith only [h,e]

private theorem deficitBound
    (ev : deficit = (sinh 0.9 / 2) * (π^2 / (π^2 + 0.81))) :
    deficit ≤ 0.46208 * sinh 0.9 := by
  have h : π^2 / (π^2 + 0.81) ≤ 0.92416 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2]
  rw [ev]
  have a := sinh_nonneg_iff.mpr (by norm_num : (0:ℝ) ≤ 0.9)
  linarith only [mul_le_mul_of_nonneg_left h a]

private theorem lowEnergy {lam b q A M E : ℝ} (s : Side b q A M E)
    (ev : deficit ≤ 0.46208 * sinh 0.9)
    (hl : 2.617 ≤ lam) (hb : 0 < b) (hq : 0 < q) (short : b ≤ 6.12*q) :
    E < lam*M := by
  have sp := sinh_pos_iff.mpr (by norm_num : (0:ℝ) < 0.9)
  have t := mul_pos hb sp
  have area : b * sinh 0.9 ≤ A := by
    linarith only [mul_le_mul_of_nonneg_left tube hb.le, short,
      mul_le_mul_of_nonneg_right pi_gt_d4.le hq.le, s.area,hq]
  have bound := mul_le_mul_of_nonneg_left ev hb.le
  have mass : 0.53792 * (b * sinh 0.9) ≤ M := by
    linarith only [s.loss,bound,area]
  have factor : (π/1.8)^2 ≤ 3.0462 := by
    rw [div_pow,div_le_iff₀ (by norm_num)]
    linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2]
  have hi := s.energy.trans (mul_le_mul_of_nonneg_left bound (sq_nonneg _))
  have lo := mul_le_mul hl mass (by positivity) (by linarith)
  have top := mul_le_mul_of_nonneg_right factor (show 0 ≤ b * (0.46208 * sinh 0.9) by positivity)
  linarith only [lo,hi,top,t]

theorem long {lam b q : ℝ}
    (h : Cut lam b q) (hl : 2.617 ≤ lam) (hb : 0 < b) (hq : 0 < q) : 6.12*q < b := by
  by_contra! short
  obtain ⟨A,M,E,A',M',E',a,c,s,t,ha,hc,r⟩ := h
  have l := mul_lt_mul_of_pos_left (lowEnergy s (deficitBound evalIntegral) hl hb hq short)
    (sq_pos_of_pos hc)
  have u := mul_lt_mul_of_pos_left (lowEnergy t (deficitBound evalIntegral) hl hb hq short)
    (sq_pos_of_pos ha)
  have e := r c (-a) (by ring)
  rw [neg_sq] at e
  linarith only [l,u,e]
#print axioms long
end Klein.Collar
