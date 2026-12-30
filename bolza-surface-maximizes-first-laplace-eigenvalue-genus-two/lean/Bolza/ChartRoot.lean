import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Bolza
open scoped NNReal
set_option maxHeartbeats 2000000

private theorem sumFour (a b c d : ℂ) :
    ‖a+b+c+d‖ ≤ ‖a‖+‖b‖+‖c‖+‖d‖ := by
  linarith only [norm_add_le a b,norm_add_le (a+b) c,norm_add_le (a+b+c) d]

/-- The root on the unit circle gives both triangle inequalities for d. -/
theorem rootBounds {b c d e x : ℂ} (hx : ‖x‖ = 1)
    (eq : x^5 + b*x^3+c*x^2+d*x+e = 0) :
    1-‖b‖-‖c‖-‖e‖ ≤ ‖d‖ ∧ ‖d‖ ≤ 1+‖b‖+‖c‖+‖e‖ := by
  have a : x^5 = -(b*x^3+c*x^2+d*x+e) := by linear_combination eq
  have h : d*x = -(x^5+b*x^3+c*x^2+e) := by linear_combination eq
  have l := sumFour (b*x^3) (c*x^2) (d*x) e
  have u := sumFour (x^5) (b*x^3) (c*x^2) e
  rw [← norm_neg,← a] at l
  rw [← norm_neg,← h] at u
  simp only [norm_mul,norm_pow,hx,one_pow,mul_one] at l u
  exact ⟨by linarith only [l], u⟩

private theorem powerStep {z w : ℂ} (hz : ‖z‖ ≤ 0.16) (hw : ‖w‖ ≤ 0.16)
    {n : ℕ} {q : ℝ} (h : ‖z^n-w^n‖ ≤ q*‖z-w‖) :
    ‖z^(n+1)-w^(n+1)‖ ≤ (0.16^n+0.16*q)*‖z-w‖ := by
  rw [show z^(n+1)-w^(n+1) = z^n*(z-w)+w*(z^n-w^n) by ring]
  apply le_trans (norm_add_le _ _)
  rw [norm_mul,norm_mul,norm_pow,add_mul,mul_assoc (0.16:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz n)
    (norm_nonneg _)) (mul_le_mul hw h (norm_nonneg _) (by norm_num))

private theorem powerEstimates {z w : ℂ} (hz : ‖z‖ ≤ 0.16) (hw : ‖w‖ ≤ 0.16) :
    ‖z^2-w^2‖ ≤ 0.32*‖z-w‖ ∧ ‖z^3-w^3‖ ≤ 0.0768*‖z-w‖ ∧
    ‖z^5-w^5‖ ≤ 0.0032768*‖z-w‖ := by
  have h1 : ‖z^1-w^1‖ ≤ 1*‖z-w‖ := by simp
  have h2 := powerStep hz hw h1
  have h3 := powerStep hz hw h2
  have h4 := powerStep hz hw h3
  have h5 := powerStep hz hw h4
  norm_num at h2 h3 h5
  exact ⟨by linarith only [h2],by linarith only [h3],by linarith only [h5]⟩

/-- The coefficient bounds give a strict self-map of the closed disk of
radius 0.16. Its Lipschitz constant is at most 1/4, so the new center can
be obtained by Banach's fixed point theorem. -/
theorem smallRoot {b c d e : ℂ} (hb : ‖b‖ ≤ 0.157113) (hc : ‖c‖ ≤ 0.309723)
    (he : ‖e‖ ≤ 0.064628) (hd : 1-‖b‖-‖c‖-‖e‖ ≤ ‖d‖) :
    ∃ z : ℂ, ‖z‖ < 0.16 ∧ z^5 + b*z^3+c*z^2+d*z+e = 0 := by
  have low : 0.468536 ≤ ‖d‖ := by linarith only [hb,hc,he,hd]
  have dp : 0 < ‖d‖ := by linarith only [low]
  let f : ℂ → ℂ := fun z => -(z^5+b*z^3+c*z^2+e)/d
  have interior (z : ℂ) (hz : ‖z‖ ≤ 0.16) : ‖f z‖ < 0.16 := by
    dsimp only [f]
    rw [norm_div,norm_neg]
    apply (div_lt_iff₀ dp).mpr
    apply lt_of_le_of_lt (sumFour _ _ _ _)
    simp only [norm_mul,norm_pow]
    have pw := pow_le_pow_left₀ (norm_nonneg z) hz
    linarith only [low,he,pw 5,
      mul_le_mul hb (pw 3) (pow_nonneg (norm_nonneg z) 3) (by norm_num),
      mul_le_mul hc (pw 2) (pow_nonneg (norm_nonneg z) 2) (by norm_num)]
  have contract (z w : ℂ) (hz : ‖z‖ ≤ 0.16) (hw : ‖w‖ ≤ 0.16) :
      ‖f z-f w‖ ≤ (1/4)*‖z-w‖ := by
    obtain ⟨h2,h3,h5⟩ := powerEstimates hz hw
    have diff : f z-f w = -((z^5-w^5)+b*(z^3-w^3)+c*(z^2-w^2))/d := by
      unfold f
      rw [← sub_div]
      congr 1
      ring
    rw [diff,norm_div,norm_neg]
    apply (div_le_iff₀ dp).mpr
    apply le_trans (norm_add_le _ _)
    apply le_trans (add_le_add_right (norm_add_le _ _) _)
    simp only [norm_mul]
    linarith only [h5,norm_nonneg (z-w),mul_le_mul_of_nonneg_right low (norm_nonneg (z-w)),
      mul_le_mul hb h3 (norm_nonneg _) (by norm_num),
      mul_le_mul hc h2 (norm_nonneg _) (by norm_num)]
  let s := Metric.closedBall (0 : ℂ) 0.16
  have mem (z : ℂ) : z ∈ s ↔ ‖z‖ ≤ 0.16 := by
    simp only [s,Metric.mem_closedBall,dist_zero_right]
  have self : Set.MapsTo f s s := fun z hz =>
    (mem (f z)).mpr (interior z ((mem z).mp hz)).le
  have banach : ContractingWith (1/4 : ℝ≥0) (self.restrict f s s) := by
    refine ⟨by apply NNReal.coe_lt_coe.mp; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro z w
    change dist (f z.val) (f w.val) ≤ (↑(1/4 : ℝ≥0) : ℝ)*dist z.val w.val
    rw [dist_eq_norm,dist_eq_norm]
    simpa using contract z.val w.val ((mem _).mp z.property) ((mem _).mp w.property)
  have initial : (0:ℂ) ∈ s := (mem _).mpr (by norm_num)
  obtain ⟨z,hz,fixed,_⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete self banach initial (edist_ne_top _ _)
  have eq : f z = z := fixed
  refine ⟨z,eq ▸ interior z ((mem z).mp hz),?_⟩
  have hd0 : d ≠ 0 := norm_pos_iff.mp dp
  unfold f at eq
  have e1 := (div_eq_iff hd0).mp eq
  linear_combination -e1

#print axioms rootBounds
#print axioms smallRoot
end Bolza
