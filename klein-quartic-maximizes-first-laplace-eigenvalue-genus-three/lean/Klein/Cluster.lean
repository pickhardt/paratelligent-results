import Signs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace Klein
open Finset
set_option maxHeartbeats 1500000
noncomputable def G : ℝ := 2.6779329066
noncomputable def excess (lam : ℕ → ℝ) : ℝ := ∑ i ∈ range 8, (lam i - G)

/-- Quantitative form of the Cauchy–Schwarz step. -/
theorem correction {m d δ : ℝ} (hm : 0 ≤ m) (hd : δ ≤ 0.000547)
    (mc : m ≤ 1.5 + d) (cs : d^2 ≤ 6 * δ * m) : d < 0.0721 := by
  have h := mul_le_mul_of_nonneg_right hd hm
  by_contra! bad
  nlinarith only [h,mc,cs,sq_nonneg (d-0.0721),bad]

/-- Positive-spectrum Gram and trace estimates still to be supplied by analysis.
The parameters are uniform bounds, with b the fraction of the budget above 2.698. -/
structure ClusterData (lam : ℕ → ℝ) where
  h0 : ℝ
  h1 : ℝ
  h3 : ℝ
  m : ℝ
  d : ℝ
  b : ℝ
  h0upper : h0 < 0.750064
  h1lower : 1.49918 < h1
  h1upper : h1 ≤ 1.5
  third : 2*h3 ≤ 3*(2/7 + (4*h0/3 - 1))
  mpos : 0 ≤ m
  maxBound : m ≤ h1+d
  cs : d^2 ≤ 6*(1-2*h1/3)*m
  tail : 0 ≤ b
  budget : b ≤ 1
  gap : ∀ i, i < 8 → G ≤ lam i
  variational : (h1-d-9*h3/4-0.36*b) * excess lam * 1240 ≤ 8*(1-b)

theorem cluster {lam : ℕ → ℝ} (a : ClusterData lam) : excess lam < 0.0142 := by
  have hd := correction a.mpos
    (show 1-2*a.h1/3 ≤ 0.000547 by linarith [a.h1lower])
    (by linarith [a.maxBound,a.h1upper]) a.cs
  have h3 : a.h3 < 0.4287 := by linarith [a.third,a.h0upper]
  have p : 0.462 < a.h1-a.d-9*a.h3/4 := by linarith [a.h1lower]
  have nonneg : 0 ≤ excess lam :=
    sum_nonneg fun i hi => sub_nonneg.mpr (a.gap i (mem_range.mp hi))
  have m := mul_le_mul_of_nonneg_right p.le nonneg
  have q : a.b ≤ 1 := by
    -- A tail budget at most one is needed before division by the Gram bound.
    exact a.budget
  have g : 0 < 0.462 - 0.36*a.b := by linarith
  by_contra! h
  have k := mul_le_mul_of_nonneg_left h g.le
  linarith only [m,k,a.variational,a.tail]

/-- A single pair-averaging step of the torus argument. -/
theorem balanceStep {left right center target oldThird newThird
    slope curvature spread shift : ℝ}
    (hthird : newThird ≤ oldThird) (hs : 0 ≤ slope) (hd : 0 ≤ spread)
    (hcost : 2*shift ≤ 4.9*spread) (hcurv : 4.9*slope ≤ curvature)
    (hmid : curvature*spread ≤ left+right-2*center)
    (htan : target-center ≤ slope*shift) :
    2*target + newThird ≤ left+right+oldThird := by
  linarith only [hthird,hmid,htan,mul_le_mul_of_nonneg_left hcost hs,
    mul_le_mul_of_nonneg_right hcurv hd]

/-- Abstract profile of the balanced tube integral. The integrated derivative
estimate is required only between T and the cutoff. -/
structure Tubes (T : ℝ) where
  D : ℝ
  massFactor : ℝ
  interaction : ℝ
  J : ℝ → ℝ
  domain : 3*3.9264 ≤ T
  spectral : D*T+2*interaction ≤ massFactor*T^2
  balance : 3*J T ≤ interaction
  diagonal : D ≤ 0.151
  mass : 0.039 ≤ massFactor
  slope : T ≤ 12.28 → 6*(J 12.28 - J T) ≤ 0.25*(12.28-T)
  endpoint : 0.006 < D*12.28+6*J 12.28-massFactor*12.28^2

theorem torusLower {T : ℝ} (a : Tubes T) : 12.28 < T := by
  by_contra! h
  have ht := a.domain
  have hsq : 23*(12.28-T) ≤ 12.28^2-T^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 12.28+T-23 by linarith)]
  have m := mul_le_mul_of_nonneg_right a.mass
    (show 0 ≤ 12.28^2-T^2 by linarith)
  have d := mul_le_mul_of_nonneg_right a.diagonal (sub_nonneg.mpr h)
  linarith only [m,d,hsq,h,a.spectral,a.balance,a.slope h,a.endpoint]

#print axioms cluster
#print axioms torusLower
end Klein
