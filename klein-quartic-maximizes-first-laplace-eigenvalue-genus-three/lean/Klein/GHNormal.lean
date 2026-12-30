import Collar

/-! # From geodesic cuts to the sine-profile estimate

On either side, the admissible length of boundary footpoints at distance
r is at most the total boundary length. Integrating the normal Jacobian
against the squared cosine gives both the loss of mass and the energy.
Gauss–Bonnet and positivity give the extra factor two when the cut
has two boundary circles on each side, even for disconnected sides.
-/
namespace Klein.Collar
open Real Set MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

structure NormalSide (n : ℕ) (b : ℝ) where
  area : ℝ
  positive : 0 < area
  gaussBonnet : ∃ m : ℤ, area = 2 * π * ((n:ℝ) + 2 * (m:ℝ))
  feet : ℝ → ℝ
  measurable : IntervalIntegrable feet volume 0 0.9
  range : ∀ r ∈ Icc (0:ℝ) 0.9, 0 ≤ feet r ∧ feet r ≤ b

namespace NormalSide
variable {n : ℕ} {b : ℝ} (a : NormalSide n b)

def weight (r : ℝ) := cos (π * r / 1.8) ^ 2 * cosh r
def loss := ∫ r in (0:ℝ)..0.9, a.feet r * weight r
def mass := a.area - a.loss
def energy := (π / 1.8)^2 * a.loss
def mean := a.area - ∫ r in (0:ℝ)..0.9, a.feet r * ((1 - sin (π * r / 1.8)) * cosh r)

theorem area_lower (hn : n = 1 ∨ n = 2) : 2 * π * (n:ℝ) ≤ a.area := by
  obtain ⟨m,h⟩ := a.gaussBonnet
  have p := a.positive
  rw [h] at p ⊢
  have k := pos_of_mul_pos_right p (by positivity)
  have z : (0:ℝ) ≤ (m:ℝ) := by
    by_contra! t
    have u : m < 0 := by exact_mod_cast t
    have v : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    rcases hn with rfl|rfl <;> norm_num at k <;> linarith
  exact mul_le_mul_of_nonneg_left (by linarith only [z]) (by positivity)

theorem lost : a.loss ≤ b * deficit := by
  have c : Continuous weight :=
    ((continuous_cos.comp ((continuous_const.mul continuous_id').div_const _)).pow _).mul continuous_cosh
  change (∫ r in (0:ℝ)..0.9, a.feet r * weight r) ≤ b * ∫ r in (0:ℝ)..0.9, weight r
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by norm_num) (a.measurable.mul_continuousOn c.continuousOn)
    ((c.intervalIntegrable _ _).const_mul b) ?_
  intro r hr
  exact mul_le_mul_of_nonneg_right (a.range r hr).2
    (mul_nonneg (sq_nonneg _) (cosh_pos _).le)

theorem estimate (hn : n = 1 ∨ n = 2) : Side b n a.area a.mass a.energy := by
  refine ⟨a.area_lower hn,?_,mul_le_mul_of_nonneg_left a.lost (sq_nonneg _)⟩
  simpa only [mass,sub_sub_cancel] using a.lost

end NormalSide

/-- Weak Rayleigh for the two sine profiles, in normal coordinates. -/
def NormalCut (lam b : ℝ) (n : ℕ) : Prop :=
  ∃ a c : NormalSide n b, 0 < a.mean ∧ 0 < c.mean ∧
    ∀ x y : ℝ, x*a.mean + y*c.mean = 0 →
      lam * (x^2*a.mass + y^2*c.mass) ≤ x^2*a.energy + y^2*c.energy

theorem NormalCut.trial {lam b : ℝ} {n : ℕ} (h : NormalCut lam b n)
    (hn : n = 1 ∨ n = 2) : Cut lam b n := by
  obtain ⟨a,c,ha,hc,e⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,a.estimate hn,c.estimate hn,ha,hc,e⟩

#print axioms NormalCut.trial
end
end Klein.Collar
