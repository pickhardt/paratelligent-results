import GLDeficit
import KDensity
/-! # Quantitative eight-dimensional Rayleigh test

The two isotypic scales come from the same two mirror tests for the
entire family. The functions are in an orthogonal eigenbasis of the
first variation, with no normalization required on the deformed metric. -/
namespace Klein.Stability
open Finset MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4700000
set_option maxRecDepth 20000

variable {S : Type} [MeasurableSpace S] {g : ℝ}

structure Direction (μ : Measure S) (coord : S → KDensity.Point)
    (c : LocalColumn g) (p q : ClassComponent c) (t eig : ℝ) where
  m : S → ℂ
  a : S → ℝ
  weight : Weight μ m t
  conformal : ∀ᵐ x ∂μ, 1 ≤ a x
  f : ℕ → S → ℝ
  v : ℕ → S → ℂ
  F : ℕ → S → ℝ
  V : ℕ → S → ℂ
  rows : ∀ i ∈ range 8, Row μ g eig m a (f i) (v i)
  mass : ∀ᵐ x ∂μ, density F x = KDensity.value (coord x)
  energy : ∀ᵐ x ∂μ, density V x = KDensity.energy (coord x)
  projected : ∑ i ∈ range 8, base μ (f i) = c.Y.u^2
  valueInt : Integrable (density (F-f)) μ
  gradInt : Integrable (density (V-v)) μ
  valueErr : (∫ x, density (F-f) x ∂μ) = c.E.u^2
  gradErr : (∫ x, density (V-v) x ∂μ) = c.E.v^2
  x : ℝ
  y : ℝ
  split : x^2 + y^2 = t^2
  traceFree : ∑ i ∈ range 8, stress μ m (v i) = 0
  frobenius : ∑ i ∈ range 8, (stress μ m (v i))^2 = (p.scale*x)^2 + (q.scale*y)^2

namespace Direction
variable {μ : Measure S} {coord : S → KDensity.Point}
    {c : LocalColumn g} {p q : ClassComponent c} {t eig : ℝ}
    (d : Direction μ coord c p q t eig)

theorem mass_sum : (∑ i ∈ range 8, moment μ d.m (d.f i)) ≤ 58*t^2 := by
  refine weighted_sum (B:=57.5) d.weight d.F d.f (fun i hi => (d.rows i hi).massInt)
    ?_ d.valueInt ?_ (by norm_num)
  · exact d.mass.mono fun z hz => hz.le.trans (KDensity.valueBounds _).2
  · rw [d.valueErr]
    exact pow_le_pow_left₀ c.E.u0 (by linarith only [c.volumeError]) 2

theorem grad_sum : (∑ i ∈ range 8, moment μ d.m (d.v i)) ≤ 185*t^2 := by
  refine weighted_sum (B:=184) d.weight d.V d.v (fun i hi => (d.rows i hi).gradInt)
    ?_ d.gradInt ?_ (by norm_num)
  · exact d.energy.mono fun z hz => hz.le.trans (KDensity.energyBounds _).2
  · rw [d.gradErr]
    exact pow_le_pow_left₀ c.E.v0 c.gradientError 2

theorem total_mass (small : c.area ≤ 25.2) :
    (∑ i ∈ range 8, base μ (d.f i)) ≤ 1450 := by
  rw [d.projected]
  linarith only [small,c.pythagoras,c.density.2,sq_nonneg c.E.u]

include d in
theorem drop (small : c.area ≤ 25.2) (ht : 0 < t) (hu : t ≤ 0.065) :
    loss t < g - eig := by
  by_contra! reject
  have lo := linear_loss ht.le hu
  have cap : loss t ≤ 1 := by unfold loss; linarith only [hu,sq_nonneg t]
  have pos : 0 ≤ g - loss t := by linarith only [cap,c.spectrum.1]
  have top : g - loss t ≤ 2.69 := by linarith only [lo,ht,c.projection.interval.2]
  have hk : 0.51*t < 1 := by linarith
  have h₂ : 0 < 1-(0.51*t)^2 := by linarith only [pow_le_pow_left₀ ht.le hu 2]
  let e := fun i => stress μ d.m (d.v i)
  let U := fun i => moment μ d.m (d.f i)
  let V := fun i => moment μ d.m (d.v i)
  let B := fun i => base μ (d.f i)
  have m₀ (i : ℕ) (_ : i ∈ range 8) : 0 ≤ U i :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have g₀ (i : ℕ) (_ : i ∈ range 8) : 0 ≤ V i :=
    integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have b₀ (i : ℕ) (_ : i ∈ range 8) : 0 ≤ B i := integral_nonneg (fun _ => sq_nonneg _)
  have large := stress_large p.classTest q.classTest d.x d.y e d.split d.frobenius
  refine deficit ht hu e U V B d.traceFree large m₀ g₀ b₀ d.mass_sum d.grad_sum (d.total_mass small) ?_
  intro i hi
  have h := (d.rows i hi).bound d.weight.bounded hk d.conformal pos (by linarith only [reject])
  change (g-loss t)*(B i - 1/(1-(0.51*t)^2)*U i) ≤ g*B i + e i + 2/(1-0.51*t)*V i at h
  have cmp := mul_le_mul_of_nonneg_right top
    (mul_nonneg (one_div_nonneg.mpr h₂.le) (m₀ i hi))
  rw [show 2.69 / (1-(0.51*t)^2) = 2.69 * (1/(1-(0.51*t)^2)) by ring]
  linarith only [h,cmp]

#print axioms drop
end Direction
end
end Klein.Stability
