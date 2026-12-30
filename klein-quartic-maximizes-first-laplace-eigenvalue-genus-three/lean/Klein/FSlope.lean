import FQuantile

/-! # Composing a Lipschitz coordinate with a smooth scalar function -/
namespace Klein.Hexagonal.Tubes
open Set Real MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
open Klein.Sys
namespace Profile
variable {X : Type} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {ρ : X → ℝ} {K : ℝ} (h : Profile μ ρ K)
    {f g : ℝ → ℝ}

private theorem mean_value {s : Set ℝ} (cs : Convex ℝ s) (df : ∀ x, HasDerivAt f (g x) x)
    {B : ℝ} (bp : 0 ≤ B) (bg : ∀ t ∈ s, ‖g t‖ ≤ B) {v w : ℝ} (hv : v ∈ s) (hw : w ∈ s) :
    dist (f v) (f w) ≤ B * dist v w := by
  have t : LipschitzOnWith (⟨B,bp⟩ : ℝ≥0) f s := by
    apply cs.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := g)
    · exact fun x _ => (df x).hasDerivWithinAt
    · exact fun x hx => bg x hx
  exact t.dist_le_mul v hv w hw

theorem test_lip (df : ∀ t, HasDerivAt f (g t) t) (cg : Continuous g) (a : ℝ) :
    ∃ k : ℝ≥0, LipschitzWith k (fun x => f (h.q x) - a) := by
  obtain ⟨B,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn cg.continuousOn
  have bp := (norm_nonneg _).trans (b 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨⟨B*(1/R),mul_nonneg bp (div_nonneg zero_le_one radius_pos.le)⟩,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_sub_right]
  change _ ≤ B*(1/R)*dist x y
  rw [mul_assoc]
  exact (mean_value (convex_Icc _ _) df bp b (h.q_range x) (h.q_range y)).trans
    (mul_le_mul_of_nonneg_left (h.q_lip.dist_le_mul x y) bp)

theorem chain_bound (df : ∀ t, HasDerivAt f (g t) t) (cg : Continuous g) (a : ℝ) (x : X) :
    slope (fun y => f (h.q y) - a) x ≤ ‖g (h.q x)‖ / R := by
  by_contra! bad
  obtain ⟨B,lo,hi⟩ := exists_between ((div_lt_iff₀ radius_pos).mp bad)
  have bp := (norm_nonneg _).trans lo.le
  obtain ⟨r,pr,br⟩ := Metric.isOpen_iff.mp (isOpen_lt cg.norm continuous_const)
    (h.q x) lo
  have o := (isOpen_ball.preimage h.q_lip.continuous).mem_nhds
    (show x ∈ h.q ⁻¹' ball (h.q x) r from mem_ball_self pr)
  obtain ⟨s,ps,bs⟩ := Metric.mem_nhds_iff.mp o
  apply (not_le.mpr ((div_lt_iff₀ radius_pos).mpr hi))
  refine csInf_le (bounds_below _ _) ⟨div_nonneg bp radius_pos.le,s,ps,?_⟩
  intro y hy
  rw [dist_sub_right,div_eq_mul_one_div B,mul_assoc]
  exact (mean_value (convex_ball _ r) df bp (fun _ hz => le_of_lt (br hz))
    (mem_ball_self pr) (bs (mem_ball'.mpr hy))).trans
    (mul_le_mul_of_nonneg_left (h.q_lip.dist_le_mul x y) bp)

end Profile
#print axioms Profile.chain_bound
end
end Klein.Hexagonal.Tubes
