import PVChange
/-! # Testing the Poisson equation with a Lipschitz right hand side
Young's inequality avoids any lower bound on the solution's variance.
The pointwise cap absorbs the difference quotient before passing to
the limit. This does not require differentiability of the test. -/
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
variable [CompactSpace X] [IsFiniteMeasure μ]
namespace Motion
variable (b : Motion μ f u w)
include b

theorem dual {K : ℝ≥0} (h : LipschitzWith K f) {g : ℝ} (p : 0 ≤ g) :
    2*g*(∫ x, f x ^ 2 ∂μ) ≤ (∫ x, slope f x ^ 2 ∂μ) + g^2*(∫ x, w x ^ 2 ∂μ) := by
  let A := fun (n : ℕ) (x : X) => cap f x (b.φ n x)
  let V := fun (n : ℕ) (x : X) => b.a n * dist x (b.φ n x)
  have ma : ∀ n, Measurable (A n) := fun n => cap_meas h (b.cφ n)
  have mv : ∀ n, Measurable (V n) :=
    fun n => (continuous_const.mul (continuous_id.dist (b.cφ n))).measurable
  have hv (n : ℕ) (x : X) : 0 ≤ V n x :=
    mul_nonneg (b.pos n) dist_nonneg
  have la : Tendsto (fun n => ∫ x, A n x ^ 2 ∂μ) atTop (𝓝 (∫ x, slope f x ^ 2 ∂μ)) :=
    square_limit ma (fun n x => ⟨cap_nonneg _ _ _,cap_bound h _ _⟩)
      (fun x => (cap_lim h x).comp (b.small x))
  have lv : Tendsto (fun n => ∫ x, V n x ^ 2 ∂μ) atTop (𝓝 (∫ x, w x ^ 2 ∂μ)) :=
    square_limit mv (fun n x => ⟨hv n x,b.d_bound n x⟩) b.speed
  have l := (b.tendsto f h.continuous).const_mul (2*g)
  simp only [←pow_two] at l
  apply le_of_tendsto_of_tendsto l (la.add (lv.const_mul (g^2)))
  filter_upwards with n
  have ia : Integrable (fun x => A n x ^ 2) μ := Integrable.of_mem_Icc 0 ((K:ℝ)^2)
    ((ma n).pow_const 2).aemeasurable (Eventually.of_forall fun x =>
      ⟨sq_nonneg _,pow_le_pow_left₀ (cap_nonneg _ _ _) (cap_bound h _ _) 2⟩)
  have iv : Integrable (fun x => V n x ^ 2) μ := Integrable.of_mem_Icc 0 (b.B^2)
    ((mv n).pow_const 2).aemeasurable (Eventually.of_forall fun x =>
      ⟨sq_nonneg _,pow_le_pow_left₀ (hv n x) (b.d_bound n x) 2⟩)
  have ib : Integrable (b.step f n) μ :=
    (b.continuous h.continuous n).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [←integral_const_mul,←integral_const_mul,←integral_add ia (iv.const_mul _)]
  apply integral_mono (ib.const_mul _) (ia.add (iv.const_mul _))
  intro x
  have t : b.step f n x ≤ A n x * V n x := by
    unfold step A V
    rw [mul_left_comm (cap _ _ _)]
    exact mul_le_mul_of_nonneg_left (cap_dist f _ _) (b.pos n)
  exact (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2*g)).trans (by
    change _ ≤ A n x ^ 2 + g^2 * V n x ^ 2
    linarith only [sq_nonneg (A n x - g * V n x)])

#print axioms dual
end Motion
end
end Klein.Hexagonal.Poisson
