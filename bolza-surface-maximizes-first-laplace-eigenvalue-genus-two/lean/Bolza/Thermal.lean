import ThermalPacking

namespace Bolza
open Set MeasureTheory Real Filter
noncomputable section
set_option maxHeartbeats 4000000
namespace Thermal

def envelope (y : ℝ) := 0.00004465*49.04 *
    (3.161 * monomial 1 4.095 y + monomial 2 4.095 y)

theorem tailBound {y : ℝ} (hy : 0 < y) :
    0 ≤ tail major y ∧ tail major y ≤ envelope y := by
  have a : sinh (4.5855+y) ≤ 49.04 * exp y := by
    rw [sinh_eq,exp_add]
    linarith only [mul_le_mul_of_nonneg_right expR.2 (exp_pos y).le,
      exp_pos (-(4.5855+y)), exp_pos y]
  unfold tail major envelope monomial
  constructor
  · have b := self_le_sinh_iff.mpr (show 0 ≤ 4.5855+y by positivity)
    exact mul_nonneg (by positivity) (le_trans (by positivity) b)
  · refine le_trans (mul_le_mul_of_nonneg_left a (by positivity)) ?_
    rw [show (1:ℝ)-1=0 by norm_num,show (2:ℝ)-1=1 by norm_num,
      rpow_one,rpow_zero,show -(4.095*y)=-(5.095*y)+y by ring,exp_add]
    exact le_of_eq (by ring)

theorem tailIntegral :
    IntegrableOn (tail major) (Ioi (0:ℝ)) ∧
    ∫ y in Ioi (0:ℝ), tail major y ≤ 0.00004465*49.04 *
       (3.161/4.095 + 1/4.095^2) := by
  have f := finite (a:=1) (by norm_num) (show 0 < 4.095 by norm_num)
  have g := finite (a:=2) (by norm_num) (show 0 < 4.095 by norm_num)
  have h : IntegrableOn envelope (Ioi (0:ℝ)) :=
    ((f.const_mul (3.161:ℝ)).add g).const_mul _
  have i : IntegrableOn (tail major) (Ioi (0:ℝ)) := by
    apply h.mono' (by apply Continuous.aestronglyMeasurable; unfold tail major; fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_of_nonneg (tailBound hy).1]
    exact (tailBound hy).2
  refine ⟨i, le_trans (setIntegral_mono_on i h measurableSet_Ioi
    (fun y hy => (tailBound hy).2)) ?_⟩
  unfold envelope
  rw [integral_const_mul,integral_add (f.const_mul (3.161:ℝ)) g,integral_const_mul,
    moment (by norm_num) (by norm_num),moment (by norm_num) (by norm_num),
    rpow_one,Gamma_one,show (2:ℝ) = ↑(2:ℕ) by norm_num,rpow_natCast,
    show Gamma ↑(2:ℕ) = 1 by simp]
  norm_num

theorem radialBound : 4*π / (cosh 1.5285 - 1) * radial major ≤ 0.0747 := by
  have ip : 0 < cosh 1.5285 - 1 := by linarith only [coshI.1]
  have h : 4*π / (cosh 1.5285 - 1) ≤ 4*3.1416 / 1.414 := by
    rw [div_le_div_iff₀ ip (by norm_num)]
    linarith only [pi_lt_d4,coshI.1]
  have g : major 0 = 0.00004465 * 3.161 := by simp [major]
  have j : radial major ≤ 0.00004465 * 3.161 * (49.04-2.414) +
      0.00004465 * 49.04 * (3.161/4.095 + 1/4.095^2) := by
    unfold radial
    rw [g]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (sub_le_sub coshR coshI.1) (by norm_num)) tailIntegral.2
  refine le_trans (mul_le_mul_of_nonneg_left j (by positivity)) ?_
  exact le_trans (mul_le_mul_of_nonneg_right h (by norm_num)) (by norm_num)
end Thermal
open Thermal

/-- Periodization and packing for the hyperbolic heat kernel. The argument
of f is the excess radius outside the ball of radius 3i. A deck translate
has distance at least 2i plus this excess. The two terms in radial are
the integral over the shell from i to 3i and the integral outside 3i. -/
def Packed (lam : ℕ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∀ y, 0 ≤ y → 0 ≤ f y) →
    (∀ y d, 0 ≤ y → 3.057+y ≤ d → kernel d ≤ f y) →
    IntegrableOn (tail f) (Ioi (0:ℝ)) →
    ∀ s : Finset ℕ, 1 + ∑ i ∈ s, heat (lam i) ≤
      exp (-0.0875) * (1/0.35 - 4 * ∫ x in Ioi (0:ℝ), defect x) +
      4*π / (cosh 1.5285 - 1) * radial f

theorem Packed.estimate {lam : ℕ → ℝ} (p : Packed lam) (s : Finset ℕ) :
    1 + ∑ i ∈ s, heat (lam i) ≤ 2.6209 := by
  have h := p major (by unfold major; fun_prop)
    (by intro y hy; unfold major; positivity)
    (fun _ _ => comparison) tailIntegral.1 s
  linarith only [h, identityBound, radialBound]

theorem Packed.budget {lam : ℕ → ℝ} (p : Packed lam) : Budget lam :=
  fun s => (p.estimate s).trans_lt (by norm_num)

theorem Thermal.Periodized.packed {lam : ℕ → ℝ} (p : Periodized lam) : Packed lam := by
  intro f cf nf bound it s
  rw [← diagonal_eq]
  exact traceBound p cf nf bound it s

/-- No quadrature table or heat trace upper bound is an input. -/
theorem Thermal.Periodized.estimate {lam : ℕ → ℝ} (p : Periodized lam) (s : Finset ℕ) :
    1 + ∑ i ∈ s, heat (lam i) ≤ 2.6209 := p.packed.estimate s

structure ThermalQuasimodes (gap : ℝ) where
  lam : ℕ → ℝ
  first : lam 0 = gap
  periodized : Periodized lam
  T : Modes lam 3 center 0.39 0.000000000004 0.00000000021
  rho : Modes lam 4 5.3536013411889699167003161 0.20 0.00000000001 0.0000000006
  E : Modes lam 2 8.2495548152006576577748647 0.83 0.00000000001 0.0000000006

theorem ThermalQuasimodes.budget {gap : ℝ} (q : ThermalQuasimodes gap) : Budget q.lam :=
  q.periodized.packed.budget

def ThermalQuasimodes.toQuasimodes {gap : ℝ} (q : ThermalQuasimodes gap) : Quasimodes gap :=
  ⟨q.lam,q.first,q.budget,q.T,q.rho,q.E⟩

theorem ThermalQuasimodes.enclosure {gap : ℝ} (q : ThermalQuasimodes gap) :
    center - 5/10000000 ≤ gap := q.toQuasimodes.enclosure

#print axioms Thermal.Periodized.estimate
#print axioms Packed.budget
#print axioms ThermalQuasimodes.enclosure
end
end Bolza
