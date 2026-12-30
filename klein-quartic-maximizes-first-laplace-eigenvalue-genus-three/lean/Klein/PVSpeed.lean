import CSSlope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # A bound for finite differences along small motions
A difference quotient need not converge at a given point. The maximum
of that quotient and the upper slope always converges to the slope. -/
namespace Klein.Hexagonal.Poisson
open Filter Set MeasureTheory Metric Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {X : Type} [MetricSpace X]

variable {f : X → ℝ} {K : ℝ≥0}

def cap (f : X → ℝ) (x y : X) :=
  max (dist (f x) (f y) / dist x y) (slope f x)

theorem cap_bound (h : LipschitzWith K f) (x y : X) :
    cap f x y ≤ K := by
  refine max_le ?_ (slope_le h x)
  rcases eq_or_ne x y with rfl|ne
  · simp
  exact (div_le_iff₀ (dist_pos.mpr ne)).mpr (h.dist_le_mul x y)

theorem cap_nonneg (f : X → ℝ) (x y : X) : 0 ≤ cap f x y :=
  (slope_nonneg f x).trans (le_max_right _ _)

theorem cap_dist (f : X → ℝ) (x y : X) :
    f y - f x ≤ cap f x y * dist x y := by
  rcases eq_or_ne x y with rfl|ne
  · simp
  apply (show f y - f x ≤ dist (f x) (f y) by
    rw [dist_comm, Real.dist_eq]; exact le_abs_self _).trans
  exact (div_le_iff₀ (dist_pos.mpr ne)).mp (le_max_left _ _)

theorem cap_lim (h : LipschitzWith K f) (x : X) :
    Tendsto (cap f x) (𝓝 x) (𝓝 (slope f x)) := by
  apply tendsto_order.2
  constructor
  · exact fun b hb => Eventually.of_forall fun y => hb.trans_le (le_max_right _ _)
  intro b hb
  obtain ⟨s,⟨ps,r,pr,v⟩,sb⟩ :=
    exists_lt_of_csInf_lt ⟨_,bound_lipschitz h x⟩ hb
  filter_upwards [ball_mem_nhds x pr] with y hy
  exact max_lt ((quotients_le ps v _ ⟨y,hy,rfl⟩).trans_lt sb) hb

variable [MeasurableSpace X] [BorelSpace X]
theorem cap_meas (h : LipschitzWith K f) {φ : X → X} (c : Continuous φ) :
    Measurable (fun x => cap f x (φ x)) :=
  ((h.continuous.dist (h.continuous.comp c)).measurable.div
    (continuous_id.dist c).measurable).max (slope_measurable h)

variable {μ : Measure X} [IsFiniteMeasure μ]
omit [MetricSpace X] [BorelSpace X] in
theorem square_limit {v : ℕ → X → ℝ} {w : X → ℝ} {C : ℝ}
    (m : ∀ n, Measurable (v n)) (bd : ∀ n x, 0 ≤ v n x ∧ v n x ≤ C)
    (lim : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (w x))) :
    Tendsto (fun n => ∫ x, v n x ^ 2 ∂μ) atTop (𝓝 (∫ x, w x ^ 2 ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C^2)
    (fun n => ((m n).pow_const 2).aestronglyMeasurable) (integrable_const _)
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (bd n x).1 (bd n x).2 _
  · exact Eventually.of_forall fun x => (lim x).pow 2

#print axioms cap_lim
end
end Klein.Hexagonal.Poisson
