import IntegralCheck
import GaussBound

/-!
# Exact real integrals of the triangular trial fields

Each output of the program is one of the integrands in §6, in the order of the
paper, followed by the area integrand. The analytic estimate and the grid sums
have separate proofs. The former applies to the *real* integrand, including
all square roots in the constant part of the program.
-/
namespace Bolza.Cub
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def I (k : ℕ) : ℝ :=
  ∫ x in Icc (0:ℝ) 1, ∫ y in Icc (0:ℝ) 1, trial.density k x y

theorem regular : (List.range 11).all trial.bound = true := by native_decide

theorem integrals (k : ℕ) (hk : k < 11) :
    ((lo k:ℝ)-10)/10^12 ≤ I k ∧ I k ≤ ((lo k:ℝ)+11)/10^12 := by
  have err : |I k - trial.total k| ≤ 1/10^11 :=
    trial.error k (List.all_eq_true.mp regular k (List.mem_range.mpr hk))
  have b := quadrature k hk
  constructor <;> linarith only [b,abs_le.mp err]

theorem I0 : 0.46147 ≤ I 0 ∧ I 0 ≤ 0.46148 := by
  have b := integrals 0 (by decide)
  norm_num [lo] at b
  constructor <;> linarith only [b]

theorem I1 : 1.77153 ≤ I 1 ∧ I 1 ≤ 1.77154 := by
  have b := integrals 1 (by decide)
  norm_num [lo] at b
  constructor <;> linarith only [b]

theorem I2 : 0.17268 ≤ I 2 ∧ I 2 ≤ 0.17269 := by
  have b := integrals 2 (by decide)
  norm_num [lo] at b
  constructor <;> linarith only [b]

theorem I3 : 1.38106 ≤ I 3 ∧ I 3 ≤ 1.38107 := by
  have b := integrals 3 (by decide)
  norm_num [lo] at b
  constructor <;> linarith only [b]

theorem I4 : 11.39316 ≤ I 4 ∧ I 4 ≤ 11.39317 := by
  have b := integrals 4 (by decide)
  norm_num [lo] at b
  constructor <;> linarith only [b]

theorem I5 : 0.011729 ≤ I 5 ∧ I 5 ≤ 0.011730 := by
  have b := integrals 5 (by decide)
  norm_num [lo] at b
  constructor <;> linarith only [b]

theorem I6 : 0.05773422 ≤ I 6 ∧ I 6 ≤ 0.05773423 := by
  have b := integrals 6 (by decide)
  norm_num [lo] at b
  constructor <;> linarith only [b]

theorem I7 : 0.00035654 ≤ I 7 ∧ I 7 ≤ 0.00035656 := by
  have b := integrals 7 (by decide)
  norm_num [lo] at b
  constructor <;> linarith only [b]

theorem I8 : 0.00004856 ≤ I 8 ∧ I 8 ≤ 0.00004857 := by
  have b := integrals 8 (by decide)
  norm_num [lo] at b
  constructor <;> linarith only [b]

theorem I9 : 0.195705 ≤ I 9 ∧ I 9 ≤ 0.195706 := by
  have b := integrals 9 (by decide)
  norm_num [lo] at b
  constructor <;> linarith only [b]

theorem I10 : 12.5663706143 ≤ I 10 ∧ I 10 ≤ 12.5663706144 := by
  have b := integrals 10 (by decide)
  norm_num [lo] at b
  constructor <;> linarith only [b]

def nf := Real.sqrt (I 0 / 3)
def nu := Real.sqrt (I 2 / 4)
def nh := Real.sqrt (I 3 / 2)
def nq := Real.sqrt (I 5 / 3)

theorem nf_sq : 3*nf^2 = I 0 := by
  rw [nf,Real.sq_sqrt (by linarith only [I0.1])]
  ring
theorem nu_sq : 4*nu^2 = I 2 := by
  rw [nu,Real.sq_sqrt (by linarith only [I2.1])]
  ring
theorem nh_sq : 2*nh^2 = I 3 := by
  rw [nh,Real.sq_sqrt (by linarith only [I3.1])]
  ring
theorem nq_sq : 3*nq^2 = I 5 := by
  rw [nq,Real.sq_sqrt (by linarith only [I5.1])]
  ring

theorem norms : 0.39 < nf ∧ 0.20 < nu ∧ 0.83 < nh ∧ 0.062 < nq := by
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [I0.1,nf_sq,show 0 ≤ nf from Real.sqrt_nonneg _]
  · nlinarith only [I2.1,nu_sq,show 0 ≤ nu from Real.sqrt_nonneg _]
  · nlinarith only [I3.1,nh_sq,show 0 ≤ nh from Real.sqrt_nonneg _]
  · nlinarith only [I5.1,nq_sq,show 0 ≤ nq from Real.sqrt_nonneg _]

theorem gradients : Real.sqrt (I 1 / I 0) < 2 ∧ Real.sqrt (I 4 / I 3) < 3 := by
  constructor
  · rw [Real.sqrt_lt' (by norm_num),div_lt_iff₀ (by linarith only [I0.1])]
    linarith only [I0.1,I1.2]
  · rw [Real.sqrt_lt' (by norm_num),div_lt_iff₀ (by linarith only [I3.1])]
    linarith only [I3.1,I4.2]

#print axioms integrals
#print axioms norms
#print axioms gradients
end
end Bolza.Cub
