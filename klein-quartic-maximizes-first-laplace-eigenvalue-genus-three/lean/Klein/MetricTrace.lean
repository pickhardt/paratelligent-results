import Curvature
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
## Logarithmic traces on a marked coordinate segment

Write each trace as a finite sum of exponentials. Subtract the initial
weighted mean slope from every exponent and restore it as an affine term.
The estimates below use the unnormalised weights. In particular they
require no estimates for their derivatives or for the ratios of weights.
-/

namespace Klein
open Real Set Finset
set_option maxHeartbeats 1600000

/-- A centered exponential expansion. For the marked traces, the individual
second-derivative bounds come from the seam formulas. The two bounds at
zero concern only the initial gradients in the coordinate box. -/
structure TraceData (F : ℝ → ℝ) where
  n : ℕ
  nonempty : 0 < n
  c : ℝ
  m : ℝ
  f : ℕ → ℝ → ℝ
  g : ℕ → ℝ → ℝ
  h : ℕ → ℝ → ℝ
  represent : ∀ x ∈ Icc (0:ℝ) 1,
    F x = (c + m*x) + log (∑ i ∈ range n, exp (f i x))
  smooth : ∀ i ∈ range n, ∀ x ∈ Icc (0:ℝ) 1,
    HasDerivAt (f i) (g i x) x ∧ HasDerivAt (g i) (h i x) x ∧
    0 ≤ h i x ∧ h i x ≤ 0.005
  centered : (∑ i ∈ range n, exp (f i 0) * g i 0) = 0
  upper : ∀ i ∈ range n, g i 0 ≤ 0.22
  variance : (∑ i ∈ range n, exp (f i 0) * (g i 0)^2) ≤
    0.0081 * ∑ i ∈ range n, exp (f i 0)

namespace TraceData
variable {F : ℝ → ℝ} (a : TraceData F)

noncomputable def Z (x : ℝ) := ∑ i ∈ range a.n, exp (a.f i x)
noncomputable def D (x : ℝ) := ∑ i ∈ range a.n, exp (a.f i x) * a.g i x
noncomputable def E (x : ℝ) := ∑ i ∈ range a.n,
  (exp (a.f i x) * a.g i x * a.g i x + exp (a.f i x) * a.h i x)

/-- The mean value identity includes the degenerate interval. -/
private theorem increment {f g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (d : ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt f (g y) y) :
    ∃ y ∈ Icc (0:ℝ) 1, f x - f 0 = g y * x := by
  rcases hx.1.eq_or_lt with e | pos
  · subst x
    exact ⟨0,hx,by ring⟩
  obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope f g pos
    (fun z hz => (d z ⟨hz.1,hz.2.trans hx.2⟩).continuousAt.continuousWithinAt)
    (fun z hz => d z ⟨hz.1.le,hz.2.le.trans hx.2⟩)
  rw [sub_zero,eq_div_iff pos.ne'] at e
  exact ⟨y,⟨hy.1.le,hy.2.le.trans hx.2⟩,e.symm⟩

theorem slope {i : ℕ} (hi : i ∈ range a.n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ a.g i x - a.g i 0 ∧ a.g i x - a.g i 0 ≤ 0.005 := by
  obtain ⟨y,hy,e⟩ := increment (f := a.g i) (g := a.h i) hx
    (fun z hz => (a.smooth i hi z hz).2.1)
  obtain ⟨l,u⟩ := (a.smooth i hi y hy).2.2
  rw [e]
  exact ⟨mul_nonneg l hx.1,(mul_le_mul_of_nonneg_right u hx.1).trans
    (by linarith only [hx.2])⟩

theorem weight {i : ℕ} (hi : i ∈ range a.n) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    exp (a.f i 0) + exp (a.f i 0) * a.g i 0 * x ≤ exp (a.f i x) ∧
    exp (a.f i x) ≤ 1.3 * exp (a.f i 0) := by
  obtain ⟨y,hy,e⟩ := increment (f := a.f i) (g := a.g i) hx
    (fun z hz => (a.smooth i hi z hz).1)
  obtain ⟨l,u⟩ := a.slope hi hy
  have lo := mul_le_mul_of_nonneg_right (sub_nonneg.mp l) hx.1
  have up := mul_le_mul_of_nonneg_right
    (show a.g i y ≤ 0.225 by linarith only [u,a.upper i hi]) hx.1
  have eq : exp (a.f i x) = exp (a.g i y * x) * exp (a.f i 0) := by
    rw [← exp_add, ← e, sub_add_cancel]
  rw [eq]
  constructor
  · have low := mul_le_mul_of_nonneg_right ((add_le_add_left lo (1:ℝ)).trans
      (show 1 + a.g i y * x ≤ exp (a.g i y * x) by
        rw [add_comm]; exact add_one_le_exp _)) (exp_pos (a.f i 0)).le
    linarith only [low]
  · apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    refine (exp_le_exp_of_le (show a.g i y * x ≤ 0.225 by linarith only [up,hx.2])).trans ?_
    apply le_trans (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    norm_num

theorem Zpos (x : ℝ) : 0 < a.Z x := by
  exact sum_pos (fun i _ => exp_pos _) ⟨0,mem_range.mpr a.nonempty⟩

theorem Zmin {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : a.Z 0 ≤ a.Z x := by
  have z := sum_le_sum (s := range a.n) (fun i hi => (a.weight hi hx).1)
  rw [sum_add_distrib,← sum_mul,a.centered,zero_mul,add_zero] at z
  exact z

/-- The elementary quadratic inequality below has equality in the same
ratio 0.09 to 0.005 that occurs in the variance estimate. -/
private theorem sqBound {g b : ℝ} (e : 0 ≤ g - b ∧ g - b ≤ 0.005) :
    g^2 ≤ 19/18*b^2 + 19*0.005^2 := by
  linarith only [sq_nonneg (b - 18*(g-b)),
    mul_nonneg (sub_nonneg.mpr e.2) (show 0 ≤ 0.005+(g-b) by linarith only [e.1])]

theorem logBound {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : a.E x ≤ 0.017 * a.Z x := by
  have pt (i) (hi : i ∈ range a.n) :
      exp (a.f i x)*a.g i x*a.g i x + exp (a.f i x)*a.h i x ≤
      0.005 * exp (a.f i x) + (1.3*(19/18)) * (exp (a.f i 0)*(a.g i 0)^2)
        + (1.3*19*0.005^2)*exp (a.f i 0) := by
    have q := mul_le_mul_of_nonneg_left (sqBound (a.slope hi hx)) (exp_pos (a.f i x)).le
    have w := mul_le_mul_of_nonneg_right (a.weight hi hx).2
      (show 0 ≤ 19/18*(a.g i 0)^2 + 19*0.005^2 by nlinarith [sq_nonneg (a.g i 0)])
    have d := mul_le_mul_of_nonneg_left (a.smooth i hi x hx).2.2.2 (exp_pos (a.f i x)).le
    linarith only [q,w,d]
  have s := sum_le_sum pt
  rw [sum_add_distrib (f := fun i => 0.005 * exp (a.f i x) +
    (1.3*(19/18)) * (exp (a.f i 0)*(a.g i 0)^2)),sum_add_distrib
    (f := fun i => 0.005 * exp (a.f i x)),← mul_sum,← mul_sum,← mul_sum] at s
  have z := a.Zmin hx
  have p := a.Zpos 0
  unfold Z at z p
  unfold E Z
  linarith only [s,z,p,a.variance]

theorem curvature : Curvature (fun x => (a.c+a.m*x) + log (a.Z x)) := by
  refine ⟨fun x => a.m + a.D x / a.Z x,
    fun x => (a.E x * a.Z x - a.D x*a.D x) / a.Z x ^ 2, ?_⟩
  intro x hx
  have z := a.Zpos x
  have d : HasDerivAt a.Z (a.D x) x :=
    HasDerivAt.sum (A := fun i y => exp (a.f i y)) (u := range a.n)
      (fun i hi => (a.smooth i hi x hx).1.exp)
  have e : HasDerivAt a.D (a.E x) x :=
    HasDerivAt.sum (A := fun i y => exp (a.f i y)*a.g i y) (u := range a.n)
      (fun i hi => (a.smooth i hi x hx).1.exp.mul (a.smooth i hi x hx).2.1)
  refine ⟨?_,(e.div d z.ne').const_add a.m,?_⟩
  · simpa only [mul_one] using
      ((((hasDerivAt_id' x).const_mul a.m).const_add a.c).add (d.log z.ne'))
  · rw [div_le_iff₀ (pow_pos z 2)]
    linarith only [mul_le_mul_of_nonneg_right (a.logBound hx) z.le,sq_nonneg (a.D x)]

include a in
theorem interpolate {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    (1-s)*F 0 + s*F 1 - 0.017*s*(1-s)/2 ≤ F s := by
  rw [a.represent 0 ⟨le_rfl,zero_le_one⟩,a.represent 1 ⟨zero_le_one,le_rfl⟩,
      a.represent s ⟨hs,hu⟩]
  exact Klein.interpolate a.curvature hs hu

#print axioms interpolate
end TraceData
end Klein
