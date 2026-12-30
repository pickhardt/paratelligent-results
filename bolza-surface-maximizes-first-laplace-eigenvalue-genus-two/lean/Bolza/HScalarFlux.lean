import HScalarLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A graph norm bound from the radial Poisson equation

Test the radial flux against its value at the outer endpoint. Completing
a square bounds the derivative of the angular mean by the square
integral of the source. A second integration then controls the central
value by both square integrals. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000

structure RadialBudget (f : ℝ → ℝ) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  witness : ∃ g : ℝ → ℝ, (∀ s ∈ Icc (0:ℝ) 1, (f s)^2 ≤ g s) ∧
    IntervalIntegrable (fun s => sinh s * g s) volume (0:ℝ) 1 ∧
    (∫ s in (0:ℝ)..1, sinh s * g s) ≤ L^2

structure RadialPoisson (u v w : ℝ → ℝ) : Prop where
  zero : w 0 = 0
  du : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt u (w s) s
  dw : ∀ s ∈ Ioc (0:ℝ) 1, HasDerivAt w (-v s - cosh s / sinh s * w s) s
  cw : ContinuousOn w (Icc 0 1)

variable {u v w : ℝ → ℝ} {L M : ℝ}

theorem RadialPoisson.flux (h : RadialPoisson u v w) (b : RadialBudget v L)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : |w r| ≤ L := by
  rcases hr.1.eq_or_lt with e|p
  · rw [← e,h.zero,abs_zero]
    exact b.nonneg
  obtain ⟨g,j,i,k⟩ := b.witness
  let F (s : ℝ) := 2*w r*sinh r*(sinh s*w s) - (w r)^2*cosh s
  let D (s : ℝ) := 2*w r*sinh r*(-sinh s*v s) - (w r)^2*sinh s
  have cf : ContinuousOn F (Icc 0 r) :=
    (continuousOn_const.mul (continuous_sinh.continuousOn.mul
      (h.cw.mono (Icc_subset_Icc le_rfl hr.2)))).sub
      (continuousOn_const.mul continuous_cosh.continuousOn)
  have d (s : ℝ) (hs : s ∈ Ioo 0 r) : HasDerivWithinAt F (D s) (Ioi s) s := by
    have e : HasDerivAt (fun t => sinh t * w t) (-sinh s*v s) s := by
      convert (hasDerivAt_sinh s).mul (h.dw s ⟨hs.1,hs.2.le.trans hr.2⟩) using 1
      have a := div_mul_cancel₀ (cosh s) (sinh_pos_iff.mpr hs.1).ne'
      linarith only [congrArg (fun x => x * w s) a]
    exact ((e.const_mul (2*w r*sinh r)).sub
      ((hasDerivAt_cosh s).const_mul ((w r)^2))).hasDerivWithinAt
  have bound (s : ℝ) (hs : s ∈ Ioo 0 r) :
      D s ≤ sinh r ^ 2 * (sinh s * g s) := by
    have a := mul_nonneg (sinh_pos_iff.mpr hs.1).le (sq_nonneg (w r + sinh r * v s))
    have e := mul_le_mul_of_nonneg_left (j s ⟨hs.1.le,hs.2.le.trans hr.2⟩)
      (mul_nonneg (sq_nonneg (sinh r)) (sinh_pos_iff.mpr hs.1).le)
    unfold D
    linarith only [a,e]
  have ii := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp i
  have ii' := ii.mono_set (Icc_subset_Icc le_rfl hr.2)
  have l := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le p.le cf d
    (ii'.const_mul ((sinh r)^2)) bound
  rw [intervalIntegral.integral_const_mul] at l
  have m : (∫ s in (0:ℝ)..r, sinh s * g s) ≤ L^2 := by
    apply le_trans _ k
    refine intervalIntegral.integral_mono_interval le_rfl p.le hr.2 ?_ i
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (sinh_pos_iff.mpr hs.1).le ((sq_nonneg _).trans (j s ⟨hs.1.le,hs.2⟩))
  have t := l.trans (mul_le_mul_of_nonneg_left m (sq_nonneg (sinh r)))
  have e : cosh r - 1 ≤ sinh r ^ 2 := by
    nlinarith only [one_le_cosh r,cosh_sq_sub_sinh_sq r]
  apply (sq_le_sq₀ (abs_nonneg _) b.nonneg).mp
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sinh_pos_iff.mpr p))
  simp only [F,sinh_zero,cosh_zero,zero_mul,mul_zero,mul_one] at t
  linarith only [t,mul_le_mul_of_nonneg_left e (sq_nonneg (w r))]

theorem RadialPoisson.center (h : RadialPoisson u v w)
    (a : RadialBudget u M) (b : RadialBudget v L) :
    |u 0| ≤ (1 + (√(cosh 1 - 1))⁻¹) * (L + M) := by
  let A := √(cosh 1 - 1)
  have pa : 0 < A := Real.sqrt_pos.mpr (sub_pos.mpr (one_lt_cosh.mpr one_ne_zero))
  have d (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : |u 0| - L ≤ |u r| := by
    rcases hr.1.eq_or_lt with e|p
    · rw [← e]
      exact sub_le_self _ b.nonneg
    have cont : ContinuousOn u (Icc 0 r) := fun t ht =>
      (h.du t ⟨ht.1,ht.2.trans hr.2⟩).continuousAt.continuousWithinAt
    obtain ⟨s,hs,e⟩ := exists_hasDerivAt_eq_slope u w p cont
      (fun t ht => h.du t ⟨ht.1.le,ht.2.le.trans hr.2⟩)
    have v' := h.flux b (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1.le,hs.2.le.trans hr.2⟩)
    rw [e,sub_zero,abs_div,abs_of_pos p] at v'
    have q := ((div_le_iff₀ p).mp v').trans (mul_le_of_le_one_right b.nonneg hr.2)
    rw [abs_sub_comm] at q
    linarith only [q,abs_sub_abs_le_abs_sub (u 0) (u r)]
  have mid : |u 0| - L ≤ A⁻¹*M := by
    by_cases e : |u 0| - L ≤ 0
    · exact e.trans (mul_nonneg (inv_nonneg.mpr pa.le) a.nonneg)
    obtain ⟨g,j,i,k⟩ := a.witness
    let C := (|u 0| - L)^2
    have sub := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le zero_le_one
      (continuous_const.mul continuous_cosh).continuousOn
      (fun t _ => ((hasDerivAt_cosh t).const_mul C).hasDerivWithinAt)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp i)
      (fun t ht => by
        let m : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
        rw [mul_comm C]
        apply mul_le_mul_of_nonneg_left _ (sinh_pos_iff.mpr ht.1).le
        have u' := pow_le_pow_left₀ (not_le.mp e).le (d t m) 2
        rw [sq_abs] at u'
        exact u'.trans (j t m))
    rw [cosh_zero,mul_one] at sub
    rw [le_inv_mul_iff₀ pa]
    apply (sq_le_sq₀ (mul_nonneg pa.le (not_le.mp e).le) a.nonneg).mp
    rw [mul_pow,show A^2 = cosh 1 - 1 from Real.sq_sqrt (sub_nonneg.mpr (one_le_cosh _))]
    unfold C at sub
    linarith only [sub,k]
  change |u 0| ≤ (1 + A⁻¹) * (L + M)
  linarith only [mid,a.nonneg,mul_nonneg (inv_nonneg.mpr pa.le) b.nonneg]

#print axioms RadialPoisson.flux
#print axioms RadialPoisson.center
end
end Bolza.Quasi.Surface
