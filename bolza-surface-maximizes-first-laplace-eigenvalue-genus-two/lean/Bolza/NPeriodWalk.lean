import RealCycles
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Regular paths on the ordinary affine locus

Time changes are allowed to pause for a nonempty interval. This gives
a concatenation operation preserving continuously differentiable
abscissae, with the integral of each differential exactly additive.
-/
namespace Bolza.Geo
open Set MeasureTheory PC.MarkedCycles
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

structure PeriodWalk (P : Quintic) where
  x : ℝ → ℂ
  y : ℝ → ℂ
  diff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ x t
  smooth : ContinuousOn (deriv x) (Icc (0:ℝ) 1)
  lift : ContinuousOn y (Icc (0:ℝ) 1)
  onCurve : ∀ t ∈ Icc (0:ℝ) 1, y t ^ 2 = P.f (x t)
  nonzero : ∀ t ∈ Icc (0:ℝ) 1, y t ≠ 0

namespace PeriodWalk
variable {P : Quintic} (p : PeriodWalk P)

def loop {x y : ℝ → ℂ} (r : RegularLoop P.f x y) : PeriodWalk P :=
  ⟨x,y,r.diff,r.smooth,r.lift,r.onCurve,r.nonzero⟩

def closed (hx : p.x 1 = p.x 0) (hy : p.y 1 = p.y 0) : RegularLoop P.f p.x p.y :=
  ⟨p.diff,p.smooth,p.lift,hx,hy,p.onCurve,p.nonzero⟩

def const (a b : ℂ) (eq : b^2 = P.f a) (n : b ≠ 0) : PeriodWalk P where
  x _ := a
  y _ := b
  diff _ _ := differentiableAt_const _
  smooth := by simp; exact continuousOn_const
  lift := continuousOn_const
  onCurve _ _ := eq
  nonzero _ _ := n

def weight (a b : ℂ) (t : ℝ) := deriv p.x t * (a + b * p.x t) / p.y t

def period (a b : ℂ) := ∫ t in (0:ℝ)..1, p.weight a b t

theorem cont_x : ContinuousOn p.x (Icc (0:ℝ) 1) :=
  fun t ht => (p.diff t ht).continuousAt.continuousWithinAt

theorem cont_weight (a b : ℂ) : ContinuousOn (p.weight a b) (Icc (0:ℝ) 1) :=
  (p.smooth.mul (continuousOn_const.add (continuousOn_const.mul p.cont_x))).div p.lift p.nonzero

variable (f : ℝ → ℝ) (d : ContDiff ℝ 1 f) (r : MapsTo f (Icc (0:ℝ) 1) (Icc 0 1))

include d r in
theorem deriv_time (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    deriv (p.x ∘ f) t = deriv f t • deriv p.x (f t) := by
  exact ((p.diff _ (r ht)).hasDerivAt.scomp t
    (d.differentiable le_rfl t).hasDerivAt).deriv

def time : PeriodWalk P where
  x := p.x ∘ f
  y := p.y ∘ f
  diff t ht := (p.diff _ (r ht)).comp t (d.differentiable le_rfl t)
  smooth := ((d.continuous_deriv le_rfl).continuousOn.smul
    (p.smooth.comp d.continuous.continuousOn r)).congr (p.deriv_time f d r)
  lift := p.lift.comp d.continuous.continuousOn r
  onCurve _ ht := p.onCurve _ (r ht)
  nonzero _ ht := p.nonzero _ (r ht)

theorem period_time (a b : ℂ) :
    (p.time f d r).period a b = ∫ t in (f 0)..(f 1), p.weight a b t := by
  have mem : f '' uIcc (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]
    exact r.image_subset
  rw [period,← intervalIntegral.integral_comp_smul_deriv'
    (fun t _ => (d.differentiable le_rfl t).hasDerivAt) (d.continuous_deriv le_rfl).continuousOn
    ((p.cont_weight a b).mono mem)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  change deriv (p.x ∘ f) t * (a+b*p.x (f t)) / p.y (f t) = deriv f t • p.weight a b (f t)
  rw [p.deriv_time f d r t ht,weight,smul_mul_assoc,smul_div_assoc]

def rev : PeriodWalk P := p.time (fun t => 1-t)
  (contDiff_const.sub contDiff_id) (by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩)

theorem period_rev (a b : ℂ) : p.rev.period a b = -p.period a b := by
  rw [rev,period_time,sub_zero,sub_self,intervalIntegral.integral_symm]
  rfl

def flip : PeriodWalk P where
  x := p.x
  y t := -p.y t
  diff := p.diff
  smooth := p.smooth
  lift := p.lift.neg
  onCurve t ht := by rw [neg_sq];exact p.onCurve t ht
  nonzero t ht := neg_ne_zero.mpr (p.nonzero t ht)

theorem period_flip (a b : ℂ) : p.flip.period a b = -p.period a b := by
  simp only [period,weight,flip,div_neg,intervalIntegral.integral_neg]

#print axioms period_time
#print axioms period_rev
#print axioms period_flip
end PeriodWalk
end
end Bolza.Geo
