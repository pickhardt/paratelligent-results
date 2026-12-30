import HHSurface
/-! # A common Dirichlet form and the two normal charts

The spectral inequality is given on the whole energy domain. Each
side supplies ordinary polar integration and the eikonal energy law.
We apply these to an explicit truncated sine, check its moments,
and combine the two extensions by zero.
-/
namespace Klein.Primitive
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

open Set MeasureTheory Collar

structure Weak (lam : ℝ) (X : Type) where
  domain : (X → ℝ) → Prop
  integral : (X → ℝ) → ℝ
  energy : (X → ℝ) → ℝ
  gap : ∀ f, domain f → integral f = 0 → lam * integral (fun x => (f x)^2) ≤ energy f
  combine : ∀ f g, domain f → domain g → (∀ x, f x * g x = 0) →
    ∀ a b : ℝ, let h := fun x => a * f x + b * g x
               domain h ∧ integral h = a * integral f + b * integral g ∧
               integral (fun x => (h x)^2) =
                 a^2 * integral (fun x => (f x)^2) + b^2 * integral (fun x => (g x)^2) ∧
               energy h = a^2 * energy f + b^2 * energy g

variable {lam b : ℝ} {n : ℕ} {X : Type} {F : Weak lam X}

structure Polar (F : Weak lam X) (n : ℕ) (b : ℝ) where
  side : NormalSide n b
  radius : X → ℝ
  range : ∀ x, radius x ∈ Icc (0:ℝ) 0.9
  coarea : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 →
    F.integral (fun x => f (radius x)) =
      side.area * f 0.9 - ∫ r in (0:ℝ)..0.9, side.feet r * ((f 0.9 - f r) * cosh r)
  positive : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → (∀ r ∈ Ioc (0:ℝ) 0.9, 0 < f r) →
    0 < F.integral (fun x => f (radius x))
  eikonal : ∀ f d : ℝ → ℝ, (∀ r, HasDerivAt f (d r) r) → Continuous d → f 0 = 0 → d 0.9 = 0 →
    F.domain (fun x => f (radius x)) ∧
    F.energy (fun x => f (radius x)) =
      ∫ r in (0:ℝ)..0.9, side.feet r * (d r ^ 2 * cosh r)

namespace Polar
def wave (r : ℝ) := sin (π * r / 1.8)
def speed (r : ℝ) := cos (π * r / 1.8) * (π / 1.8)
theorem zero : wave 0 = 0 := by simp [wave]
theorem top : wave 0.9 = 1 := by
  rw [wave,show π * 0.9 / 1.8 = π/2 by ring,sin_pi_div_two]
theorem diff (r : ℝ) : HasDerivAt wave (speed r) r := by
  unfold wave speed
  simpa using (((hasDerivAt_id' r).const_mul π).div_const 1.8).sin
theorem cont : Continuous wave := by unfold wave;fun_prop

variable (p : Polar F n b)
def test (x : X) := wave (p.radius x)

theorem mean : F.integral p.test = p.side.mean := by
  have e := p.coarea wave cont zero
  rw [top,mul_one] at e
  exact e

theorem pos : 0 < p.side.mean := by
  rw [← p.mean]
  apply p.positive wave cont zero
  intro r hr
  apply sin_pos_of_pos_of_lt_pi
  · have u := hr.1; positivity
  · apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 1.8)).mpr
    exact mul_lt_mul_of_pos_left (by linarith only [hr.2]) pi_pos

theorem norm : F.integral (fun x => (p.test x)^2) = p.side.mass := by
  have u := p.coarea (fun r => wave r ^ 2) (cont.pow 2) (by simp [zero])
  simp only [top,one_pow,mul_one] at u
  unfold test
  rw [u,NormalSide.mass,NormalSide.loss]
  have id (x : ℝ) : 1 - sin x ^ 2 = cos x ^ 2 := by linarith only [sin_sq_add_cos_sq x]
  simp only [wave,NormalSide.weight,id]

theorem dirichlet : F.domain p.test ∧ F.energy p.test = p.side.energy := by
  have c : Continuous speed := by unfold speed; fun_prop
  obtain ⟨a,h⟩ := p.eikonal wave speed diff c zero (by
    rw [speed,show π * 0.9 / 1.8 = π/2 by ring,cos_pi_div_two,zero_mul])
  refine ⟨a,h.trans ?_⟩
  rw [NormalSide.energy,NormalSide.loss,← intervalIntegral.integral_const_mul]
  apply congrArg (fun f : ℝ → ℝ => ∫ r in (0:ℝ)..0.9, f r)
  funext r
  unfold speed NormalSide.weight
  ring

theorem glue (q : Polar F n b) (h : ∀ x, p.radius x = 0 ∨ q.radius x = 0) :
    NormalCut lam b n := by
  refine ⟨p.side,q.side,p.pos,q.pos,?_⟩
  intro a c eq
  have dis (x : X) : p.test x * q.test x = 0 := by
    unfold test
    rcases h x with k|k <;> simp only [k,zero,zero_mul,mul_zero]
  obtain ⟨u,v,w,e⟩ := F.combine _ _ p.dirichlet.1 q.dirichlet.1 dis a c
  rw [p.mean,q.mean,eq] at v
  have t := F.gap _ u v
  rw [w,e,p.norm,q.norm,p.dirichlet.2,q.dirichlet.2] at t
  exact t

#print axioms glue
end Polar
end
end Klein.Primitive
