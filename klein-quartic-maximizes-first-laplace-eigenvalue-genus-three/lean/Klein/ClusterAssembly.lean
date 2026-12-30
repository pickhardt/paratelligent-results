import Mathlib.Topology.Algebra.InfiniteSum.Ring
import ClusterDirection
import ClusterGram
import ClusterPoly
import ClusterScalarOrigin
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Real.Sqrt

/-! The high-frequency loss and the low-frequency energy are charged
to the two disjoint restrictions of one spectral integral. -/
namespace Klein
open Finset Scalar
noncomputable section
set_option maxHeartbeats 3000000

/-- Squared spectral coefficients in an orthogonalizing basis of the
eight-dimensional space of traceless directions. The chosen rows may
a priori have zero length after projection. -/
structure SpectralFrame (lam : ℕ → ℝ) where
  h0 : ℝ
  h1 : ℝ
  h3 : ℝ
  b : ℝ
  m : ℝ
  scalar : ScalarData h0 h1 h3 b
  maximizer : Direction h1 h3 m
  attained : maximizer.D = m
  direction : ℕ → Direction h1 h3 m
  rows : SpectralRows
  power : ℕ → ℕ → ℝ
  nonneg : ∀ j ∈ range 8, ∀ i, 0 ≤ power j i
  cutLow : ∀ i ∈ range rows.N, lam i ≤ 2.698
  cutHigh : ∀ i, 2.698 ≤ lam (i+rows.N)
  square : ∀ j ∈ range 8, ∀ i ∈ range rows.N, (rows.u j i)^2 = P (lam i)*power j i
  cubicTail : ∀ j ∈ range 8, HasSum
    (fun i => P (lam (i+rows.N))*power j (i+rows.N))
    ((direction j).D + 3/4*(direction j).cubic - rows.mass j)
  charge : ℕ → ℝ
  highTrace : (∑ j ∈ range 8, charge j) = 8*b
  highSeries : ∀ j ∈ range 8, HasSum
    (fun i => W (lam (i+rows.N))*power j (i+rows.N)) (charge j)
  lowTrace : (∑ j ∈ range 8, ∑ i ∈ range rows.N, W (lam i)*power j i) =
    8*(scalar.L (poly Signs.varianceT variance.tm) / allowance)

namespace SpectralFrame
variable {lam : ℕ → ℝ} (a : SpectralFrame lam)

theorem chargeBound (gap : G ≤ lam 0) (ord : Monotone lam) (fund : 0 < allowance)
    (j : ℕ) (hj : j ∈ range 8) : a.charge j ≤ 8*a.b := by
  rw [← a.highTrace]
  apply single_le_sum (f:=a.charge) _ hj
  intro k hk
  rw [← (a.highSeries k hk).tsum_eq]
  apply tsum_nonneg
  intro i
  have hx := gap.trans (ord (Nat.zero_le (i+a.rows.N)))
  refine mul_nonneg (div_nonneg ?_ fund.le) (a.nonneg _ hk _)
  exact mul_nonneg (by exact_mod_cast (show 0 ≤ variance.tm by decide))
    (Signs.varianceT_sign _ _ (sub_nonneg.mpr hx) zero_le_one)

theorem rowBound (gap : G ≤ lam 0) (ord : Monotone lam) (fund : 0 < allowance)
    {d : ℝ} (hd : 0 ≤ d) (eq : d^2 = 6*(1-2*a.h1/3)*a.m)
    (j : ℕ) (hj : j ∈ range 8) :
    a.h1-d-9*a.h3/4-0.36*a.b ≤ a.rows.mass j := by
  have u := ((a.direction j).bounds a.maximizer.mpos hd eq).2
  have s := (a.highSeries j hj).mul_left (0.045:ℝ)
  have r := hasSum_le (fun i => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (high _ fund (a.cutHigh i)) (a.nonneg j hj _))
    (a.cubicTail j hj) s
  linarith only [r,u,a.chargeBound gap ord fund j hj]

theorem comparison (gap : G ≤ lam 0) (ord : Monotone lam)
    (fund : 0 < allowance) (budget : a.scalar.L (poly Signs.varianceT variance.tm) / allowance ≤ 1-a.b)
    {d : ℝ} (hd : 0 ≤ d) (eq : d^2 = 6*(1-2*a.h1/3)*a.m)
    (hz : 0 < a.h1-d-9*a.h3/4-0.36*a.b) :
    (a.h1-d-9*a.h3/4-0.36*a.b)*excess lam*1240 ≤ 8*(1-a.b) := by
  have fan := a.rows.compare ord gap hz (a.rowBound gap ord fund hd eq)
  apply (mul_le_mul_of_nonneg_right fan (by norm_num : (0:ℝ) ≤ 1240)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℝ) ≤ 8))
  rw [← a.lowTrace,sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [a.square j hj i hi]
  linarith only [mul_le_mul_of_nonneg_right (low _ fund
    (gap.trans (ord (Nat.zero_le i))) (a.cutLow i hi)) (a.nonneg j hj i)]

def data (ord : Monotone lam) (gap : G ≤ lam 0) (a : SpectralFrame lam) : ClusterData lam := by
  obtain ⟨h0,h1,b⟩ := a.scalar.bounds Signs.varianceQ_sign Signs.varianceT_sign
    Signs.firstQ_sign Signs.firstT_sign
  obtain ⟨fund,tail,charge⟩ := a.scalar.funds Signs.varianceQ_sign Signs.varianceT_sign
  let d := Real.sqrt (6*(1-2*a.h1/3)*a.m)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have eq : d^2 = 6*(1-2*a.h1/3)*a.m := Real.sq_sqrt
    (mul_nonneg (by linarith only [a.scalar.h1upper]) a.maximizer.mpos)
  have maxB := a.maximizer.maxBound a.attained hd eq
  have err := correction a.maximizer.mpos (show 1-2*a.h1/3 ≤ 0.000547 by linarith only [h1])
    (by linarith only [maxB,a.scalar.h1upper]) eq.le
  have h3 := a.scalar.third Signs.Third_sign
  have hz : 0 < a.h1-d-9*a.h3/4-0.36*a.b := by linarith only [h1,h3,h0,b,err]
  exact ⟨a.h0,a.h1,a.h3,a.m,d,a.b,h0,h1,a.scalar.h1upper,h3,
    a.maximizer.mpos,maxB,eq.le,tail,b,fun i _ => gap.trans (ord (Nat.zero_le i)),
    a.comparison gap ord fund charge hd eq hz⟩

theorem bound (ord : Monotone lam) (gap : G ≤ lam 0) (a : SpectralFrame lam) :
    excess lam < 0.0142 := cluster (data ord gap a)

#print axioms bound
end SpectralFrame
end
end Klein
