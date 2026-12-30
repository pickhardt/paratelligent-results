import WEvaluation
import WCoreSmooth
import WCoreDense

/-! The scalar Sobolev inequality on smooth chamber fields gives
continuous values for the entire closed graph. An L² limit along the
core is identified with the uniform limit of continuous representatives. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas Filter
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 36000
attribute [local instance] faces_full

/-- A uniform pointwise Sobolev estimate, only for actual C² fields. -/
def SobolevBound : Prop :=
  ∃ C : ℝ≥0, ∀ (P : RealField) (_ : ∀ i, ContDiff ℝ 2 (P i)) (w : Raw), HasJet P w →
    ∀ x : Faces, ‖P x.1 x.2.val‖ ≤ (C:ℝ) * ‖w‖

private theorem smooth_eq {P : RealField} (h : ∀ i, ContDiff ℝ 2 (P i))
    {w : Raw} (e : HasJet P w) :
    continuousRep (valL w) = fun x : Faces => P x.1 x.2.val :=
  continuousRep_eq _ (field_cont P h) e.value

private theorem core_cont {w : Raw} (h : w ∈ core) :
    Continuous (continuousRep (valL w)) := by
  obtain ⟨P,d,e⟩ := h
  rw [smooth_eq d e]
  exact field_cont P d

open Classical in
private def coreFun (w : Raw) : C(Faces,ℝ) :=
  if h : w ∈ core then ⟨continuousRep (valL w),core_cont h⟩ else 0

private theorem coreFun_apply {w : Raw} (h : w ∈ core) (x : Faces) :
    coreFun w x = continuousRep (valL w) x := by
  rw [coreFun,dif_pos h]
  rfl

private theorem core_lipschitz (a : SobolevBound)
    (hs : ∀ w ∈ core, ∀ z ∈ core, w-z ∈ core) :
    ∃ C : ℝ≥0, LipschitzOnWith C coreFun core := by
  obtain ⟨C,h⟩ := a
  refine ⟨C,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro w hw z hz
  obtain ⟨P,d,e⟩ := hs w hw z hz
  rw [dist_eq_norm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have r := congrFun (smooth_eq d e) x
  rw [map_sub,map_sub,Pi.sub_apply] at r
  rw [ContinuousMap.sub_apply,coreFun_apply hw,coreFun_apply hz,r]
  exact h P d _ e x

private theorem coreLp {w : Raw} (h : w ∈ core) :
    ContinuousMap.toLp 2 μ ℝ (coreFun w) = valL w := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (coreFun w),continuousRep_ae (valL w)]
    with x e f
  exact e.trans ((coreFun_apply h x).trans f)

theorem value_completion (a : SobolevBound) (hs : ∀ w ∈ core, ∀ z ∈ core, w-z ∈ core)
    (hc : closure core = (D : Set Raw)) : ContinuousValues := by
  obtain ⟨C,hC⟩ := core_lipschitz a hs
  intro z
  have m : z.val ∈ closure core := by rw [hc]; exact z.property
  obtain ⟨w,hw,t⟩ := mem_closure_iff_seq_limit.mp m
  have h : CauchySeq (coreFun ∘ w) := hC.cauchySeq_comp t.cauchySeq (Set.range_subset_iff.mpr hw)
  obtain ⟨f,p⟩ := cauchySeq_tendsto_of_complete h
  have q := ((ContinuousMap.toLp 2 μ ℝ (E := ℝ)).continuous.tendsto f).comp p
  have r : Tendsto (valL ∘ w) atTop (𝓝 (ContinuousMap.toLp 2 μ ℝ f)) := by
    refine q.congr' (Eventually.of_forall fun n => ?_)
    exact coreLp (hw n)
  have u := tendsto_nhds_unique ((valL.continuous.tendsto z.val).comp t) r
  refine ⟨f,f.continuous,?_⟩
  rw [u]
  exact ContinuousMap.coeFn_toLp μ f

theorem SobolevBound.values (a : SobolevBound) : ContinuousValues :=
  value_completion a (fun _ hw _ hz => smoothJets.sub_mem hw hz) closure_jets

#print axioms value_completion
#print axioms SobolevBound.values
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
