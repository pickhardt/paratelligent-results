import FifteenDisk
import Mathlib.Analysis.SpecialFunctions.Integrals

/-! # The radial test functions

The only use of the angular power series is pointwise. The secant
slope at zero is monotone, so the secant through the zero of the
signed weight gives an upper bound after multiplication by that
weight. Its linear term integrates to zero. This avoids interchanging
an infinite sum with a signed integral.
-/
namespace Bolza.Crossing
open MeasureTheory DiskTests
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Radial change of variables at a point, with t the squared disk
radius. The coefficients are the squared Taylor norms in a frame
centered at x. Only the first two coefficients are used separately. -/
structure RadialData (P : JetPair ν) (x : Ω) where
  w : Ω → ℝ
  ann : Ω → ℝ
  b : ℝ
  wronskian : ‖B 1 P.u 0 1 x‖^2 = P.U x * b
  intW : Integrable w ν
  intW2 : Integrable (fun y => w y ^ 2) ν
  intWU : Integrable (fun y => w y * P.U y) ν
  intA : Integrable ann ν
  intA2 : Integrable (fun y => ann y ^ 2) ν
  intAU : Integrable (fun y => ann y * P.U y) ν
  massW : (∫ y, w y ∂ν) = ∫ t in (0:ℝ)..r, 1-c*t
  sqW : (∫ y, w y ^ 2 ∂ν) = ∫ t in (0:ℝ)..r, (1-t)^2*(1-c*t)^2
  massA : (∫ y, ann y ∂ν) = ∫ t in (0.1:ℝ)..s, ((1-t)⁻¹)^2
  indicator : ∀ᵐ y ∂ν, ann y ^ 2 = ann y
  A : ℝ → ℝ
  coeff : ℕ → ℝ
  cont : ContinuousOn A (Set.Icc 0 s)
  series : ∀ t ∈ Set.Icc 0 s, HasSum (fun i => coeff i * t^i) (A t)
  nonneg : ∀ i, 0 ≤ coeff i
  at_zero : coeff 0 = P.U x
  at_one : b ≤ coeff 1
  disk : (∫ y, w y * P.U y ∂ν) = ∫ t in (0:ℝ)..r, (1-t)^2*(1-c*t)*A t
  annulus : (∫ y, ann y * P.U y ∂ν) = ∫ t in (0.1:ℝ)..s, A t

namespace RadialData
variable {P : JetPair ν} {x : Ω}

private def p₀ (t : ℝ) := t-t^2+t^3/3-c*(t^2/2-2*t^3/3+t^4/4)
private def p₁ (t : ℝ) := t^2/2-2*t^3/3+t^4/4-c*(t^3/3-t^4/2+t^5/5)

private theorem p₀_deriv (t : ℝ) : HasDerivAt p₀ ((1-t)^2*(1-c*t)) t := by
  have d := hasDerivAt_id' t
  have e := ((d.sub (d.pow 2)).add ((d.pow 3).div_const 3)).sub
    (((((d.pow 2).div_const 2).sub (((d.pow 3).const_mul 2).div_const 3)).add
      ((d.pow 4).div_const 4)).const_mul c)
  convert e using 1
  norm_num
  ring

private theorem p₁_deriv (t : ℝ) : HasDerivAt p₁ ((1-t)^2*(1-c*t)*t) t := by
  have d := hasDerivAt_id' t
  have e := ((((d.pow 2).div_const 2).sub (((d.pow 3).const_mul 2).div_const 3)).add
    ((d.pow 4).div_const 4)).sub
    (((((d.pow 3).div_const 3).sub ((d.pow 4).div_const 2)).add
      ((d.pow 5).div_const 5)).const_mul c)
  convert e using 1
  norm_num
  ring

/-- The test eliminates the linear part of every affine function. -/
theorem affine (a b : ℝ) :
    (∫ t in (0:ℝ)..r, (1-t)^2*(1-c*t)*(a+b*t)) = J*a := by
  have d (t : ℝ) (_ : t ∈ Set.uIcc 0 r) :
      HasDerivAt (fun y => a*p₀ y+b*p₁ y) ((1-t)^2*(1-c*t)*(a+b*t)) t := by
    convert ((p₀_deriv t).const_mul a).add ((p₁_deriv t).const_mul b) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (by
    apply Continuous.intervalIntegrable
    fun_prop)]
  have e : p₁ r = 0 := by norm_num [p₁, c, r]
  rw [e, show p₀ r = J by rfl]
  simp [p₀,p₁,mul_comm]

theorem mass_disk : (∫ t in (0:ℝ)..r, 1-c*t) = I := by
  rw [intervalIntegral.integral_sub (intervalIntegrable_const)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const]
  simp [I]
  ring

theorem square_disk : (∫ t in (0:ℝ)..r, (1-t)^2*(1-c*t)^2) = J := by
  rw [← mul_one J, ← affine 1 (-c)]
  apply intervalIntegral.integral_congr
  intro t _
  ring

theorem mass_annulus : (∫ t in (0.1:ℝ)..s, ((1-t)⁻¹)^2) = D := by
  have nz (t : ℝ) (h : t ∈ Set.uIcc 0.1 s) : 1-t ≠ 0 := by
    rw [Set.uIcc_of_le (by norm_num [s])] at h
    exact sub_ne_zero.mpr (ne_of_gt (h.2.trans_lt (by norm_num [s])))
  have d (t : ℝ) (h : t ∈ Set.uIcc 0.1 s) :
      HasDerivAt (fun y => (1-y)⁻¹) (((1-t)⁻¹)^2) t := by
    convert ((hasDerivAt_id' t).const_sub 1).inv (nz t h) using 1
    simp [inv_pow]
  have f : ContinuousOn (fun t => 1-t) (Set.uIcc 0.1 s) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ((f.inv₀ nz).pow 2).intervalIntegrable]
  norm_num [D,s]

theorem secant (d : RadialData P x) {t u : ℝ} (ht : t ∈ Set.Icc 0 s)
    (hu : u ∈ Set.Icc 0 s) (htu : t ≤ u) :
    u * (d.A t - P.U x) ≤ t * (d.A u - P.U x) := by
  have tail (v : ℝ) (hv : v ∈ Set.Icc 0 s) :
      HasSum (fun n : ℕ => d.coeff (n+1) * v^(n+1)) (d.A v - P.U x) := by
    simpa only [Finset.sum_range_one, d.at_zero, pow_zero, mul_one] using
      (hasSum_nat_add_iff' 1).mpr (d.series v hv)
  refine hasSum_le (fun n => ?_) ((tail _ ht).mul_left u) ((tail _ hu).mul_left t)
  rw [pow_succ, pow_succ]
  have e := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 htu n)
    (mul_nonneg (mul_nonneg ht.1 hu.1) (d.nonneg (n+1)))
  linarith only [e]

theorem signed (d : RadialData P x) (t : ℝ) (ht : t ∈ Set.Icc 0 r) :
    (1-t)^2*(1-c*t)*d.A t ≤
      (1-t)^2*(1-c*t)*(P.U x + (c*(d.A (1/c)-P.U x))*t) := by
  have mem : t ∈ Set.Icc 0 s := ⟨ht.1, ht.2.trans (by norm_num [r,s])⟩
  have hc : 0 < c := by norm_num [c,r]
  have mid : 1/c ∈ Set.Icc 0 s := by norm_num [Set.mem_Icc,s,c,r]
  rcases le_total t (1/c) with l|l
  · have sign : 0 ≤ 1-c*t := by linarith only [(le_div_iff₀ hc).mp l]
    have h := mul_le_mul_of_nonneg_left (d.secant mem mid l) hc.le
    rw [← mul_assoc, mul_one_div_cancel hc.ne'] at h
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (mul_nonneg (sq_nonneg _) sign)
  · have sign : 1-c*t ≤ 0 := by linarith only [(div_le_iff₀ hc).mp l]
    have h := mul_le_mul_of_nonneg_left (d.secant mid mem l) hc.le
    rw [← mul_assoc c (1/c), mul_one_div_cancel hc.ne'] at h
    exact mul_le_mul_of_nonpos_left (by linarith only [h])
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) sign)

theorem disk_bound (d : RadialData P x) : (∫ y, d.w y * P.U y ∂ν) ≤ J * P.U x := by
  rw [d.disk, ← affine _ (c*(d.A (1/c)-P.U x))]
  have ha : ContinuousOn d.A (Set.Icc 0 r) :=
    d.cont.mono (Set.Icc_subset_Icc_right (by norm_num [r,s]))
  apply intervalIntegral.integral_mono_on (by norm_num [r]) _ _ d.signed
  · apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num [r])
    exact ContinuousOn.mul (by fun_prop) ha
  · apply Continuous.intervalIntegrable
    fun_prop

theorem first_two (d : RadialData P x) (t : ℝ) (ht : t ∈ Set.Icc 0.1 s) :
    P.U x + d.b*t ≤ d.A t := by
  have h : 0 ≤ t := le_trans (by norm_num) ht.1
  have hsum := sum_le_hasSum (Finset.range 2)
    (fun i _ => mul_nonneg (d.nonneg i) (pow_nonneg h i)) (d.series t ⟨h, ht.2⟩)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, d.at_zero, pow_zero, pow_one,
    mul_one, zero_add] at hsum
  exact le_trans (add_le_add_left (mul_le_mul_of_nonneg_right d.at_one h) _) hsum

theorem annulus_bound (d : RadialData P x) :
    P.U x * (s-0.1) + d.b * (s^2-0.01)/2 ≤ ∫ y, d.ann y * P.U y ∂ν := by
  have h : (0.1:ℝ) ≤ s := by norm_num [s]
  have ha : ContinuousOn d.A (Set.Icc 0.1 s) :=
    d.cont.mono (Set.Icc_subset_Icc_left (by norm_num))
  have e := intervalIntegral.integral_mono_on (μ := volume) h
    (by apply Continuous.intervalIntegrable; fun_prop)
    (ha.intervalIntegrable_of_Icc h) d.first_two
  rw [intervalIntegral.integral_add (intervalIntegrable_const)
    (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul] at e
  rw [d.annulus]
  linarith only [e]

def tests (d : RadialData P x) : DiskTests P x where
  w := d.w
  ann := d.ann
  b := d.b
  intW := d.intW
  intW2 := d.intW2
  intWU := d.intWU
  intA := d.intA
  intA2 := d.intA2
  intAU := d.intAU
  massW := d.massW.trans mass_disk
  sqW := d.sqW.trans square_disk
  massA := d.massA.trans mass_annulus
  sqA := (integral_congr_ae d.indicator).trans (d.massA.trans mass_annulus)
  disk := d.disk_bound
  annulus := d.annulus_bound
  wronskian := d.wronskian

#print axioms tests
end RadialData
end
end Bolza.Crossing
