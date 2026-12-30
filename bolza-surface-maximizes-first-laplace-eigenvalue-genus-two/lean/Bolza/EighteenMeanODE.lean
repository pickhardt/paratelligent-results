import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

/-! # A lower bound on the hyperbolic radial mean

The singular equation is used only on the open interval. Both the
energy and the flux have continuous extensions at the center. -/
namespace Bolza.MeanODE
open Set Real
set_option maxHeartbeats 2200000

private theorem gain {f : ℝ → ℝ} (h : ContinuousOn f (Icc 0 1))
    (g : ∀ s ∈ Ioo (0:ℝ) 1, ∃ d : ℝ, HasDerivAt f d s ∧ 0 ≤ d)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : f 0 ≤ f r := by
  have m : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) h
    · rw [interior_Icc]
      intro y hy
      obtain ⟨d,e,_⟩ := g y hy
      exact e.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      obtain ⟨d,e,p⟩ := g y hy
      rw [e.deriv]
      exact p
  exact m (left_mem_Icc.mpr zero_le_one) hr hr.1

private theorem hyper {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    2*(cosh r-1) ≤ r*sinh r := by
  have q (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : sinh s ≤ s*cosh s := by
    have j := gain (f:=fun x => x*cosh x-sinh x)
      ((continuous_id.mul continuous_cosh).sub continuous_sinh).continuousOn
      (fun x hx => ⟨_,((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x),
        by linarith only [mul_nonneg hx.1.le (sinh_pos_iff.mpr hx.1).le]⟩) hs
    simpa using j
  have h := gain (f:=fun x => x*sinh x-2*(cosh x-1))
    ((continuous_id.mul continuous_sinh).sub
      (continuous_const.mul (continuous_cosh.sub continuous_const))).continuousOn
    (fun x hx => ⟨_,((hasDerivAt_id' x).mul (hasDerivAt_sinh x)).sub
      (((hasDerivAt_cosh x).sub_const 1).const_mul 2),
      by linarith only [q x ⟨hx.1.le,hx.2.le⟩]⟩) hr
  simpa using h

theorem lower {b v : ℝ → ℝ} {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 4)
    (init : b 0 = 1) (zero : v 0 = 0)
    (db : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt b (v s) s)
    (dv : ∀ s ∈ Set.Ioc (0:ℝ) 1, HasDerivAt v (-lam*b s - Real.cosh s / Real.sinh s * v s) s)
    (cv : ContinuousOn v (Set.Icc 0 1)) (r : ℝ) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    1-r^2 ≤ b r := by
  have cb : ContinuousOn b (Icc 0 1) :=
    fun s hs => (db s hs).continuousAt.continuousWithinAt
  have bound (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : b s ≤ 1 := by
    have en := gain (f:=fun t => -(v t * v t + lam*(b t * b t)))
      ((cv.mul cv).add (continuousOn_const.mul (cb.mul cb))).neg (by
        intro x hx
        have u := db x ⟨hx.1.le,hx.2.le⟩
        have w := dv x ⟨hx.1,hx.2.le⟩
        refine ⟨_,((w.mul w).add ((u.mul u).const_mul lam)).neg,?_⟩
        have e := mul_nonneg (div_nonneg (cosh_pos x).le (sinh_pos_iff.mpr hx.1).le)
          (sq_nonneg (v x))
        linarith only [e]) hs
    simp only [zero,init,zero_mul,zero_add,one_mul,mul_one,neg_le_neg_iff] at en
    have h : b s * b s ≤ 1 := by
      apply le_of_mul_le_mul_left _ hl
      linarith only [en,sq_nonneg (v s)]
    nlinarith only [h,sq_nonneg (b s - 1)]
  have slope (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ v s + 2*s := by
    have flux := gain (f:=fun t => sinh t * v t + lam*(cosh t-1))
      ((continuous_sinh.continuousOn.mul cv).add
        (continuousOn_const.mul (continuous_cosh.continuousOn.sub continuousOn_const))) (by
        intro x hx
        refine ⟨_,((hasDerivAt_sinh x).mul (dv x ⟨hx.1,hx.2.le⟩)).add
          (((hasDerivAt_cosh x).sub_const 1).const_mul lam),?_⟩
        have p := sinh_pos_iff.mpr hx.1
        have h := mul_nonneg (mul_nonneg hl.le p.le)
          (sub_nonneg.mpr (bound x ⟨hx.1.le,hx.2.le⟩))
        have a := div_mul_cancel₀ (cosh x) p.ne'
        linarith only [h,congrArg (fun z => z * v x) a]) (show s ∈ Icc (0:ℝ) 1 from ⟨hs.1.le,hs.2.le⟩)
    simp only [sinh_zero,cosh_zero,zero_mul,sub_self,mul_zero,add_zero] at flux
    apply le_of_mul_le_mul_left _ (sinh_pos_iff.mpr hs.1)
    linarith only [flux,hyper (r:=s) ⟨hs.1.le,hs.2.le⟩,
      mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (one_le_cosh s))]
  have h := gain (f:=fun s => b s+s*s)
    (cb.add (continuous_id.mul continuous_id).continuousOn)
    (fun s hs => ⟨_,(db s ⟨hs.1.le,hs.2.le⟩).add ((hasDerivAt_id' s).mul (hasDerivAt_id' s)),
      by linarith only [slope s hs]⟩) hr
  simp only [init,zero_mul,add_zero] at h
  linarith only [h]

#print axioms lower
end Bolza.MeanODE
