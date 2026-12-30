import FSMetric

/-! Local length comparison in the normalized coordinates. A path is
used only through its displacement and length integrals. This permits
piecewise smooth competitors, and no parametrization choice is fixed
beyond taking the parameter interval to be [0,1]. -/
namespace Klein.Hexagonal.Stretch
open MeasureTheory Set Filter Topology Metric
open scoped NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 36000

variable {X : Type} [MetricSpace X] {φ : ℂ → X}

def segmentMeasure : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsFiniteMeasure segmentMeasure := by
  refine ⟨?_⟩
  simp [segmentMeasure,Real.volume_Icc]

/-- On every sufficiently short scale compare distance with the cost
of the straight segment, and read a minimizing curve by its velocity.
For the lower bound only the integrated displacement is needed. -/
def PathMetric (φ : ℂ → X) : Prop :=
  ∃ A : ℂ → (ℂ →L[ℝ] ℂ), ContinuousAt A 0 ∧ A 0 = ContinuousLinearMap.id ℝ ℂ ∧
    ∀ V ∈ 𝓝 (0:ℂ), ∃ U ∈ 𝓝 (0:ℂ), ∀ a ∈ U, ∀ b ∈ U,
      let cost := fun t : ℝ => ‖A (_root_.AffineMap.lineMap a b t) (b-a)‖
      Integrable cost segmentMeasure ∧
      dist (φ a) (φ b) ≤ ∫ t, cost t ∂segmentMeasure ∧
      ∃ γ v : ℝ → ℂ, (∀ᵐ t ∂segmentMeasure, γ t ∈ V) ∧
        Integrable v segmentMeasure ∧ (∫ t, v t ∂segmentMeasure) = b-a ∧
        Integrable (fun t => ‖A (γ t) (v t)‖) segmentMeasure ∧
        (∫ t, ‖A (γ t) (v t)‖ ∂segmentMeasure) ≤ dist (φ a) (φ b)

private theorem frame_bounds {A : ℂ → (ℂ →L[ℝ] ℂ)} (c : ContinuousAt A 0)
    (z : A 0 = ContinuousLinearMap.id ℝ ℂ) {k : ℝ} (l : 1 < k) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball (0:ℂ) r, ∀ v : ℂ,
      ‖A x v‖ ≤ k * ‖v‖ ∧ ‖v‖ ≤ k * ‖A x v‖ := by
  have kp : 0 < k := by linarith
  have ep : 0 < (k-1)/k := div_pos (by linarith) kp
  obtain ⟨r,p,sub⟩ := Metric.mem_nhds_iff.mp (c.preimage_mem_nhds (ball_mem_nhds (A 0) ep))
  refine ⟨r,p,?_⟩
  intro x hx v
  have b : ‖A x - A 0‖ < (k-1)/k := by
    rw [← dist_eq_norm]
    exact sub hx
  have d := ((A x - A 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right b.le (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,z,ContinuousLinearMap.id_apply] at d
  have tri (a b : ℂ) : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
    simpa only [sub_add_cancel] using norm_add_le (a - b) b
  constructor
  · have q : (k-1)/k ≤ k-1 := div_le_self (by linarith) l.le
    have t := d.trans (mul_le_mul_of_nonneg_right q (norm_nonneg _))
    linarith only [t,tri (A x v) v]
  · have t := mul_le_mul_of_nonneg_left d kp.le
    rw [← mul_assoc,mul_div_cancel₀ _ kp.ne'] at t
    have b' := tri v (A x v)
    rw [norm_sub_rev] at b'
    linarith only [t,mul_le_mul_of_nonneg_left b' kp.le]

theorem PathMetric.tangent (h : PathMetric φ) : Tangent φ := by
  obtain ⟨A,c,z,path⟩ := h
  intro k l
  obtain ⟨r,p,q⟩ := frame_bounds c z l
  obtain ⟨U,m,hU⟩ := path (ball 0 r) (ball_mem_nhds _ p)
  refine ⟨U ∩ ball 0 r,inter_mem m (ball_mem_nhds _ p),?_,?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    obtain ⟨i,t,_⟩ := hU a ha.1 b hb.1
    let cost := fun t : ℝ => ‖A (_root_.AffineMap.lineMap a b t) (b-a)‖
    have upper : ∀ᵐ t ∂segmentMeasure, cost t ≤ (k:ℝ) * ‖b-a‖ := by
      apply ae_restrict_of_forall_mem measurableSet_Icc
      intro t ht
      exact (q _ ((convex_ball (0:ℂ) r).lineMap_mem ha.2 hb.2 ht) _).1
    have s := t.trans (integral_mono_ae i (integrable_const _) upper)
    rw [integral_const,measureReal_def,segmentMeasure,Measure.restrict_apply_univ,
      Real.volume_Icc,sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul] at s
    rwa [dist_comm a b,dist_eq_norm b a]
  · intro a ha b hb
    obtain ⟨_,_,γ,v,d,i,t,j,w⟩ := hU a ha.1 b hb.1
    have low : ∀ᵐ s ∂segmentMeasure, ‖v s‖ ≤ (k:ℝ) * ‖A (γ s) (v s)‖ :=
      d.mono fun s hs => (q _ hs _).2
    have s := (norm_integral_le_integral_norm (μ:=segmentMeasure) v).trans
      (integral_mono_ae i.norm (j.const_mul _) low)
    rw [t,integral_const_mul] at s
    rw [dist_comm a b,dist_eq_norm b a]
    exact s.trans (mul_le_mul_of_nonneg_left w k.coe_nonneg)

#print axioms PathMetric.tangent
end
end Klein.Hexagonal.Stretch
