import PVSpeed
/-! # Derivatives of transported integrals
The sampling times can be any sequence approaching zero from the right.
Here a is the reciprocal step size, φ the forward map, J the density of
the pushforward (the Jacobian of the inverse). -/
namespace Klein.Hexagonal.Poisson
open Filter Set MeasureTheory Metric Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {X : Type} [MetricSpace X]
variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {f u w : X → ℝ}

structure Motion (μ : Measure X) (f u w : X → ℝ) where
  a : ℕ → ℝ
  pos : ∀ n, 0 ≤ a n
  φ : ℕ → X → X
  J : ℕ → X → ℝ
  cφ : ∀ n, Continuous (φ n)
  cJ : ∀ n, Continuous (J n)
  change : ∀ n (p : X → ℝ), Continuous p →
    (∫ x, p (φ n x) ∂μ) = ∫ x, p x * J n x ∂μ
  B : ℝ
  d_bound : ∀ n x, a n * dist x (φ n x) ≤ B
  j_bound : ∀ n x, |a n * (J n x - 1)| ≤ B
  small : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 x)
  speed : ∀ x, Tendsto (fun n => a n * dist x (φ n x)) atTop (𝓝 (w x))
  jac : ∀ x, Tendsto (fun n => a n * (J n x - 1)) atTop (𝓝 (f x))
  along : ∀ x, Tendsto (fun n => a n * (u (φ n x) - u x)) atTop (𝓝 (w x ^ 2))

namespace Motion
variable (b : Motion μ f u w)

def step (p : X → ℝ) (n : ℕ) (x : X) := b.a n * (p (b.φ n x) - p x)

omit [BorelSpace X] in
theorem continuous {p : X → ℝ} (c : Continuous p) (n : ℕ) :
    Continuous (b.step p n) :=
  continuous_const.mul ((c.comp (b.cφ n)).sub c)

omit [BorelSpace X] in
theorem step_bound {p : X → ℝ} {L : ℝ≥0} (h : LipschitzWith L p) (n : ℕ) (x : X) :
    ‖b.step p n x‖ ≤ L * b.B := by
  rw [step,norm_mul,Real.norm_of_nonneg (b.pos n),←dist_eq_norm,dist_comm]
  calc
    _ ≤ b.a n * (L * dist x (b.φ n x)) :=
      mul_le_mul_of_nonneg_left (h.dist_le_mul _ _) (b.pos _)
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (b.d_bound n x) L.coe_nonneg

variable [CompactSpace X] [IsFiniteMeasure μ]
theorem tendsto (p : X → ℝ) (c : Continuous p) :
    Tendsto (fun n => ∫ x, b.step p n x ∂μ) atTop (𝓝 (∫ x, p x * f x ∂μ)) := by
  have hp : Integrable p μ := c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have eq (n : ℕ) : (∫ x, b.step p n x ∂μ) = ∫ x, p x * (b.a n * (b.J n x - 1)) ∂μ := by
    have h : Integrable (fun x => p (b.φ n x)) μ :=
      (c.comp (b.cφ n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have j : Integrable (fun x => p x * b.J n x) μ :=
      (c.mul (b.cJ n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold step
    rw [integral_const_mul,integral_sub h hp,b.change n p c,←integral_sub j hp,
      ←integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp; ring)
  simp_rw [eq]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖p x‖ * b.B)
    (fun n => (c.mul (continuous_const.mul ((b.cJ n).sub continuous_const))).aestronglyMeasurable)
    (hp.norm.mul_const _)
  · intro n
    filter_upwards with x
    rw [norm_mul,Real.norm_eq_abs (b.a n * _)]
    exact mul_le_mul_of_nonneg_left (b.j_bound n x) (norm_nonneg _)
  · exact Eventually.of_forall fun x => tendsto_const_nhds.mul (b.jac x)

include b in
theorem green {L : ℝ≥0} (h : LipschitzWith L u) :
    (∫ x, u x * f x ∂μ) = ∫ x, w x ^ 2 ∂μ := by
  apply tendsto_nhds_unique (b.tendsto u h.continuous)
  exact tendsto_integral_of_dominated_convergence (fun _ => (L : ℝ) * b.B)
    (fun n => (b.continuous h.continuous n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (b.step_bound h n))
    (Eventually.of_forall b.along)

#print axioms green
end Motion
end
end Klein.Hexagonal.Poisson
