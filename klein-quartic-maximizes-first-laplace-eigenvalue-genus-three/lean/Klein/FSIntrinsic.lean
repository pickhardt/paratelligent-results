import FSPath

/-! Intrinsic length criterion. The variable v is the a.e. velocity
of an absolutely continuous path. Its primitive starts at a. -/
namespace Klein.Hexagonal.Stretch
open MeasureTheory Set Filter Topology Metric
open scoped NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 36000

variable {X : Type} [MetricSpace X] {φ : ℂ → X}

def trace (a : ℂ) (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  (∫ s in Icc 0 t, v s) + a

def costs (A : ℂ → (ℂ →L[ℝ] ℂ)) (r : ℝ) (a b : ℂ) : Set ℝ :=
  {L | ∃ v : ℝ → ℂ, Integrable v segmentMeasure ∧ (∫ t, v t ∂segmentMeasure) = b-a ∧
    MapsTo (trace a v) (Icc 0 1) (ball 0 r) ∧
    Integrable (fun t => ‖A (trace a v t) (v t)‖) segmentMeasure ∧
    L = ∫ t, ‖A (trace a v t) (v t)‖ ∂segmentMeasure}

def Intrinsic (φ : ℂ → X) : Prop :=
  ∃ A : ℂ → (ℂ →L[ℝ] ℂ), ContinuousAt A 0 ∧ A 0 = ContinuousLinearMap.id ℝ ℂ ∧
    ∀ R : ℝ, 0 < R → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ContinuousOn A (ball 0 r) ∧
      ∃ U ∈ 𝓝 (0:ℂ), ∀ a ∈ U, ∀ b ∈ U, IsGLB (costs A r a b) (dist (φ a) (φ b))

private theorem straight {A : ℂ → (ℂ →L[ℝ] ℂ)} {r : ℝ} (c : ContinuousOn A (ball 0 r))
    {a b : ℂ} (ha : a ∈ ball 0 r) (hb : b ∈ ball 0 r) :
    (∫ t : ℝ, ‖A (_root_.AffineMap.lineMap a b t) (b-a)‖ ∂segmentMeasure) ∈ costs A r a b := by
  let l : ℝ → ℂ := _root_.AffineMap.lineMap a b
  have h : MapsTo l (Icc 0 1) (ball 0 r) := (convex_ball (0:ℂ) r).mapsTo_lineMap ha hb
  have u : Continuous l := by
    change Continuous (fun t : ℝ => _root_.AffineMap.lineMap a b t)
    simp only [_root_.AffineMap.lineMap_apply_module']
    fun_prop
  have j : ContinuousOn (fun t => ‖A (l t) (b-a)‖) (Icc (0:ℝ) 1) :=
    ((c.comp u.continuousOn h).clm_apply continuousOn_const).norm
  have eq : trace a (fun _ => b-a) =ᵐ[segmentMeasure] l := by
    apply ae_restrict_of_forall_mem measurableSet_Icc
    intro t ht
    simp [trace,l,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal ht.1,
      _root_.AffineMap.lineMap_apply_module']
  refine ⟨fun _ => b-a,integrable_const _,?_,?_,?_,?_⟩
  · simp [segmentMeasure,measureReal_def,Real.volume_Icc]
  · intro t ht
    simpa [trace,l,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal ht.1,
      _root_.AffineMap.lineMap_apply_module'] using h ht
  · apply (j.integrableOn_compact isCompact_Icc).congr
    exact eq.symm.mono fun t e => by simp only [e]
  · exact integral_congr_ae (eq.symm.mono fun _ e => congrArg (fun x => ‖A x (b-a)‖) e)

open private frame_bounds from FSPath

theorem Intrinsic.tangent (h : Intrinsic φ) : Tangent φ := by
  obtain ⟨A,c,z,path⟩ := h
  intro k l
  obtain ⟨R,p,q⟩ := frame_bounds c z l
  obtain ⟨r,pr,d,ct,U,m,hU⟩ := path R p
  have sub : ball (0:ℂ) r ⊆ ball 0 R := ball_subset_ball d
  refine ⟨U ∩ ball 0 r,inter_mem m (ball_mem_nhds _ pr),?_,?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have H := (hU a ha.1 b hb.1).1 (straight ct ha.2 hb.2)
    let cost := fun t : ℝ => ‖A (_root_.AffineMap.lineMap a b t) (b-a)‖
    have upper : ∀ᵐ t ∂segmentMeasure, cost t ≤ (k:ℝ) * ‖b-a‖ := by
      apply ae_restrict_of_forall_mem measurableSet_Icc
      intro t ht
      exact (q _ (sub ((convex_ball (0:ℂ) r).lineMap_mem ha.2 hb.2 ht)) _).1
    by_cases i : Integrable cost segmentMeasure
    · have s := H.trans (integral_mono_ae i (integrable_const _) upper)
      rw [integral_const,measureReal_def,segmentMeasure,Measure.restrict_apply_univ,
        Real.volume_Icc,sub_zero,ENNReal.ofReal_one,ENNReal.toReal_one,one_smul] at s
      rwa [dist_comm a b,dist_eq_norm b a]
    · exact H.trans ((integral_undef i).trans_le (mul_nonneg k.coe_nonneg dist_nonneg))
  · intro a ha b hb
    rw [dist_comm a b,dist_eq_norm b a,← div_le_iff₀' (show 0 < (k:ℝ) by linarith)]
    apply (hU a ha.1 b hb.1).2
    rintro _ ⟨v,i,t,f,j,rfl⟩
    have low : ∀ᵐ s ∂segmentMeasure, ‖v s‖ ≤ (k:ℝ) * ‖A (trace a v s) (v s)‖ :=
      ae_restrict_of_forall_mem measurableSet_Icc fun s hs => (q _ (sub (f hs)) _).2
    have w := (norm_integral_le_integral_norm (μ:=segmentMeasure) v).trans
      (integral_mono_ae i.norm (j.const_mul _) low)
    rw [t,integral_const_mul] at w
    exact (div_le_iff₀' (by linarith : 0 < (k:ℝ))).mpr w

#print axioms Intrinsic.tangent
end
end Klein.Hexagonal.Stretch
