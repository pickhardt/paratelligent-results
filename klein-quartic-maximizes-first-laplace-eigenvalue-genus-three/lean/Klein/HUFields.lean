import HTrace
import HLDisk
import GDTrial
import HUAverage
import Mathlib.Algebra.QuadraticDiscriminant

/-! # The conformal equation and its weak tests

The intermediate area density is 1−e, where e is the squared norm
of the harmonic Beltrami differential. The sign convention gives
div(A∇v) = (1−e) exp(2v)−1. At a maximum the divergence is nonpositive.
The potential Z represents arclength supported on the 21 old curves
with respect to the quadratic form of Δ+2.
-/
namespace Klein.Core
open MeasureTheory Real Finset Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def reaction (e v : ℝ) := (1-e)*exp (2*v)-1

structure Conformal (t L : ℝ) where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  path : ℕ → ℝ → Ω
  v : Ω → ℝ
  Z : Ω → ℝ
  e : Ω → ℝ
  g : Ω → ℝ
  h : Ω → ℝ
  /-- Pointwise energy pairings A(∇v,∇v), A(∇v,∇Z) and ⟨∇v,∇Z⟩. -/
  U : Ω → ℝ
  A : Ω → ℝ
  D : Ω → ℝ
  ht : 0 ≤ t
  hu : t ≤ 0.14
  hL : 0 < L
  along : ∀ i ∈ range 21, ContinuousOn (fun s => v (path i s)) (Icc 0 L)
  orbit : Orbit t
  row : Ω → SixVector
  base : ∀ p, e p = orbit.translate row 0 p
  localChart : ∀ p x, Stability.Centered (evaluate (row p) x) (√(sqSize x))
  mass : (∫ p, e p ∂μ) = t^2
  lower : ∃ p, (∀ x, v p ≤ v x) ∧ 0 ≤ reaction (e p) (v p)
  upper : ∃ p, (∀ x, v x ≤ v p) ∧ reaction (e p) (v p) ≤ 0
  elliptic : ∀ p, (1-sqrt (e p))*(g p)^2 ≤ (1+sqrt (e p))*U p
  distortion : ∀ p, (1-sqrt (e p))^2 * (D p - A p)^2 ≤ 4*(g p)^2*(e p*(h p)^2)
  weakU : (∫ p, U p ∂μ) + (∫ p, reaction (e p) (v p) * v p ∂μ) = 0
  weakZ : (∫ p, A p ∂μ) + (∫ p, reaction (e p) (v p) * Z p ∂μ) = 0
  source : (∑ i ∈ range 21, (∫ s, v (path i s) ∂arc L)) =
    (∫ p, D p ∂μ) + 2*(∫ p, v p * Z p ∂μ)
  constant : 2*(∫ p, Z p ∂μ) = ∑ _i ∈ range 21, (∫ _s : ℝ, (1:ℝ) ∂arc L)
  Zpos : ∀ p, 0 ≤ Z p
  collars : Source.Trace L ((∫ p, (h p)^2 ∂μ) + 2*(∫ p, (Z p)^2 ∂μ))
  invariant : ∀ w : Ω → ℝ, w = Z ∨ w = (fun p => (h p)^2) →
    orbit.Integrals μ row e w
  ie : Integrable e μ
  iv : Integrable (fun p => (v p)^2) μ
  iu : Integrable U μ
  ig : Integrable (fun p => (g p)^2) μ
  ia : Integrable A μ
  idot : Integrable D μ
  iz : Integrable Z μ
  ih : Integrable (fun p => (h p)^2) μ
  iw : Integrable (fun p => e p * (h p)^2) μ
  iev : Integrable (fun p => e p * v p) μ
  iez : Integrable (fun p => e p * Z p) μ
  ivz : Integrable (fun p => v p * Z p) μ
  irv : Integrable (fun p => reaction (e p) (v p) * v p) μ
  irz : Integrable (fun p => reaction (e p) (v p) * Z p) μ

attribute [instance] Conformal.meas

theorem Conformal.dual {t L : ℝ} (a : Conformal t L) :
    (∫ p, (a.h p)^2 ∂a.μ) + 2*(∫ p, (a.Z p)^2 ∂a.μ) ≤ 26^2 :=
  a.collars.bound (add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _))))

theorem Conformal.evaluation {t L : ℝ} (a : Conformal t L) (p : a.Ω) (x : SixVector) :
    ‖evaluate (a.row p) x‖^2 ≤ 0.51^2 * sqSize x := by
  have q := pow_le_pow_left₀ (norm_nonneg _) ((a.localChart p x).bound (sqrt_nonneg _)) 2
  rw [mul_pow,sq_sqrt (by unfold sqSize; positivity : 0 ≤ sqSize x)] at q
  exact q

theorem Conformal.positive {t L : ℝ} (a : Conformal t L) (p : a.Ω) : 0 ≤ a.e p := by
  rw [a.base]
  exact sq_nonneg _

theorem Conformal.small {t L : ℝ} (a : Conformal t L) (p : a.Ω) :
    a.e p ≤ (0.51*t)^2 := by
  rw [a.base,Orbit.translate,mul_pow,← a.orbit.unitary 0]
  exact a.evaluation _ _

theorem energyCS {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {x y p : Ω → ℝ}
    (ix : Integrable x μ) (iy : Integrable y μ) (ip : Integrable p μ)
    (hx : ∀ u, 0 ≤ x u) (hy : ∀ u, 0 ≤ y u) (bound : ∀ u, p u ^ 2 ≤ x u * y u) :
    (∫ u, p u ∂μ) ≤ sqrt (∫ u, x u ∂μ) * sqrt (∫ u, y u ∂μ) := by
  have d : ∀ r : ℝ, 0 ≤ (∫ u, x u ∂μ) * (r*r) + (2*(∫ u, p u ∂μ))*r + (∫ u, y u ∂μ) := by
    intro r
    have h (u : Ω) : 0 ≤ (r*r)*x u + (2*r)*p u + y u := by
      rcases (hx u).eq_or_lt with a|a
      · have h := bound u
        rw [← a,zero_mul] at h
        have z : p u = 0 := by nlinarith only [h]
        simp [z,← a,hy u]
      · apply nonneg_of_mul_nonneg_left _ a
        nlinarith only [sq_nonneg (r*x u+p u),bound u]
    have e := integral_nonneg (μ := μ) (f := fun u => (r*r)*x u + (2*r)*p u + y u) h
    dsimp only at e
    have i : Integrable (fun u => r * r * x u + 2 * r * p u) μ := (ix.const_mul _).add (ip.const_mul _)
    rw [integral_add i iy,
      integral_add (ix.const_mul _) (ip.const_mul _),integral_const_mul,integral_const_mul] at e
    linarith only [e]
  have q := discrim_le_zero d
  unfold discrim at q
  apply le_of_not_gt
  intro h
  have e := pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,sq_sqrt (integral_nonneg hx),sq_sqrt (integral_nonneg hy)] at e
  nlinarith only [q,e]

end
end Klein.Core

