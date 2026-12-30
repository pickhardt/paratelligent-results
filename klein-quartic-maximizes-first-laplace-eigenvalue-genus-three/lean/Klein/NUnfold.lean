import NTube
import Mathlib.MeasureTheory.Function.Floor

/-! # Unfolding the mass and energy of a tube function
Integrals over the surface against a sum over the group become integrals over
the plane, and then over one period of the cylinder. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
open Spline.Axis (time)
open Torus (box)
open Spline (regular)
open Spline.Cylinder (Divergence)
open Spline.Deck.Patches.Window (band eval ix frac)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-- A locally Lipschitz function has bounded gradient on compact sets. -/
theorem gradient_bound {U : V → ℝ} (h : LocallyLipschitz U) {K : Set V} (hK : IsCompact K) :
    ∃ C, ∀ p ∈ K, ‖fderiv ℝ U p‖ ≤ C := by
  choose c t ht hl using h
  obtain ⟨s,_,hs⟩ := hK.elim_nhds_subcover (fun x => interior (t x)) fun x _ => interior_mem_nhds.mpr (ht x)
  refine ⟨∑ x ∈ s, (c x:ℝ),fun p hp => ?_⟩
  obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp (hs hp)
  refine (norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp m) (hl x)).trans ?_
  exact Finset.single_le_sum (f := fun x => (c x:ℝ)) (fun x _ => (c x).coe_nonneg) hx

theorem gradient_ae {U : V → ℝ} (h : LocallyLipschitz U) : ∀ᵐ p ∂(volume : Measure V), DifferentiableAt ℝ U p := by
  letI : Measure.IsAddHaarMeasure (volume : Measure V) := by
    rw [Measure.volume_eq_prod ℝ ℝ]; infer_instance
  choose K t ht hl using h
  obtain ⟨s,cs,hs⟩ := TopologicalSpace.countable_cover_nhds fun x => interior_mem_nhds.mpr (ht x)
  have all := (ae_ball_iff cs).mpr fun x (_ : x ∈ s) => (hl x).ae_differentiableWithinAt_of_mem (μ := volume)
  filter_upwards [all] with p hp
  have : p ∈ ⋃ x ∈ s, interior (t x) := by rw [hs]; trivial
  obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp this
  exact (hp x hx (interior_subset m)).differentiableAt (mem_interior_iff_mem_nhds.mp m)

theorem eval_measurable {b : Spline.Field} (hb : regular b) : Measurable (eval b) := by
  have e : eval b = fun x => ∑ n ∈ Finset.range 15, {x | ix x = n}.indicator (fun x => b n (6*|x|-n)) x := by
    funext x
    have m : ix x ∈ Finset.range 15 := Finset.mem_range.mpr (by unfold ix; omega)
    rw [Finset.sum_eq_single_of_mem _ m]
    · exact (indicator_of_mem (s := {y | ix y = ix x}) rfl _).symm
    · intro n _ hn
      exact indicator_of_not_mem (s := {y | ix y = n}) (fun k => hn k.symm) _
  rw [e]
  refine Finset.measurable_sum _ fun n hn => ((hb n hn).measurable.comp (by fun_prop)).indicator ?_
  have : Measurable ix := by
    unfold ix
    exact (Nat.measurable_floor.comp (by fun_prop : Measurable fun x : ℝ => 6*|x|)).min measurable_const
  exact this (measurableSet_singleton n)

theorem eval_bound {b : Spline.Field} (hb : regular b) : ∃ C, 0 ≤ C ∧ ∀ x ∈ band, |eval b x| ≤ C := by
  have k (n : ℕ) : ∃ C, n ∈ Finset.range 15 → ∀ y ∈ Icc (0:ℝ) 1, |b n y| ≤ C := by
    by_cases hn : n ∈ Finset.range 15
    · obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hb n hn).continuousOn (s := Icc (0:ℝ) 1)
      exact ⟨C,fun _ => hC⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose C hC using k
  have pos (n : ℕ) (hn : n ∈ Finset.range 15) : 0 ≤ C n := (abs_nonneg _).trans (hC n hn 0 (by simp))
  refine ⟨∑ n ∈ Finset.range 15, C n,Finset.sum_nonneg pos,fun x hx => ?_⟩
  obtain ⟨m,f,_⟩ := Spline.Deck.Patches.Window.cell hx
  exact (hC _ m _ f).trans (Finset.single_le_sum pos m)

theorem cometric_sum {ι : Type*} (p : V) (L : Covector) (J : Finset ι) (M : ι → Covector) :
    cometric p L (∑ i ∈ J, M i) = ∑ i ∈ J, cometric p L (M i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert _ _ n ih => rw [Finset.sum_insert n,Finset.sum_insert n,cometric_add,ih]

variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l) (h : GenusThree S)
include h

/-- The sum over the group integrates to the integral over the plane. -/
theorem unfold_integral {Φ : V → ℝ} (m : Measurable Φ) (i : Integrable Φ SurfaceGroup.skyArea) :
    ∫ v in h.cell G.loops, ∑' γ : S.Δ, Φ (γ • v) ∂SurfaceGroup.skyArea = ∫ v, Φ v ∂SurfaceGroup.skyArea := by
  haveI := h.discrete.plane
  haveI := group_countable S.Δ V
  haveI := G.area_invariant
  letI : MeasurableSpace S.Δ := ⊤
  haveI : MeasurableSMul S.Δ V :=
    { measurable_const_smul := fun γ => (continuous_const_smul γ).measurable
      measurable_smul_const := fun _ => measurable_from_top }
  have D := h.cell_fundamental G.loops
  rw [D.integral_eq_tsum'' Φ i,integral_tsum]
  · intro γ
    exact (m.comp (continuous_const_smul γ).measurable).aestronglyMeasurable
  · rw [←D.lintegral_eq_tsum'' fun v => ‖Φ v‖ₑ]
    exact i.2.ne

/-- A bounded function on one period of the cylinder is integrable. -/
theorem period_integrable (i : ℕ) {g : V → ℝ} (m : Measurable g) {C : ℝ}
    (b : ∀ p ∈ band ×ˢ Icc 0 (l i), |g p| ≤ C) (z : ∀ p, p ∉ band ×ˢ Icc 0 (l i) → g p = 0) :
    Integrable g volume ∧ Integrable (fun w => g (along G i w)) SurfaceGroup.skyArea ∧
      ∫ w, g (along G i w) ∂SurfaceGroup.skyArea = ∫ p, g p := by
  have _ := h
  have K : IsCompact (band ×ˢ Icc 0 (l i)) := isCompact_Icc.prod isCompact_Icc
  have a : Integrable g volume := by
    have e : g = (band ×ˢ Icc 0 (l i)).indicator g := by
      funext p
      by_cases hp : p ∈ band ×ˢ Icc 0 (l i)
      · rw [indicator_of_mem hp]
      · rw [indicator_of_not_mem hp,z p hp]
    rw [e,integrable_indicator_iff K.measurableSet]
    exact Measure.integrableOn_of_bounded K.measure_lt_top.ne m.aestronglyMeasurable
      ((ae_restrict_iff' K.measurableSet).mpr (.of_forall b))
  have E := (tube G i).measurableEmbedding
  have e : (fun w => g (along G i w)) ∘ tube G i = g := by
    funext p; change g ((tube G i).symm (tube G i p)) = _; rw [(tube G i).symm_apply_apply]
  refine ⟨a,((tube_area G i).integrable_comp_emb E).mp (by rwa [e]),?_⟩
  rw [←(tube_area G i).integral_comp E]
  exact integral_congr_ae (.of_forall fun p => congrFun e p)

variable (H : Homology G) (B : @Spline.Deck.Patches.Window.Geometry l H.cycles.toFamily S.borel (h.area G.loops)) (i : ℕ) (hi : l i/2 ∈ box)

theorem cylinder_tame {u : S.Point → ℝ} (hu : Tame S u) : LocallyLipschitz ((u ∘ S.project) ∘ tube G i) := by
  have _ := h
  refine LocallyLipschitz.comp hu ?_
  have c : ContDiff ℝ 1 (tube G i) := by
    have r : ContDiff ℝ 1 (Spline.Deck.Patches.Fermi.root) := by
      unfold Spline.Deck.Patches.Fermi.root
      exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity
    exact (shift_smooth G _).comp (f := fermi) (contDiff_fst.prodMk
      ((r.comp contDiff_fst).mul (Real.contDiff_sinh.comp contDiff_snd)))
  exact c.locallyLipschitz

open Classical in
/-- The mass of a tube function against a test function. -/
theorem unfold_mass {u : S.Point → ℝ} (hu : Tame S u) {b : Spline.Field} (hb : regular b) :
    Integrable (fun x => u x*B.single i hi b x) (h.area G.loops) ∧
    Integrable (fun p : V => if p.2 ∈ Ico 0 (l i) then ((u ∘ S.project) ∘ tube G i) p*wave b p.1 else 0) volume ∧
    ∫ x, u x*B.single i hi b x ∂h.area G.loops =
      ∫ p : V, if p.2 ∈ Ico 0 (l i) then ((u ∘ S.project) ∘ tube G i) p*wave b p.1 else 0 := by
  haveI := h.finite G.loops
  haveI := h.compactSpace
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
  obtain ⟨C,hC0,hC⟩ := eval_bound hb
  have I : Integrable (fun x => u x*B.single i hi b x) (h.area G.loops) := by
    have s := (Spline.Deck.Patches.Window.single_int B hi b hb).1
    exact s.bdd_mul (hu.continuous.aestronglyMeasurable) ⟨M,fun x => hM x trivial⟩
  refine ⟨I,?_⟩
  let g : V → ℝ := fun p => if p.2 ∈ Ico 0 (l i) then ((u ∘ S.project) ∘ tube G i) p*wave b p.1 else 0
  have mw : Measurable (wave b) := Measurable.ite measurableSet_Icc (eval_measurable hb) measurable_const
  have mg : Measurable g := Measurable.ite (measurable_snd measurableSet_Ico)
    (((hu.continuous.comp S.project_cont).comp (tube G i).continuous).measurable.mul (mw.comp measurable_fst)) measurable_const
  obtain ⟨a,j,e⟩ := period_integrable G h i mg (C := M*C) (by
    rintro p ⟨hp,_⟩
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM (S.project (tube G i p)) trivial)
    dsimp only [g]
    split
    · rw [abs_mul,wave,if_pos hp]
      exact mul_le_mul (hM _ trivial) (hC _ hp) (abs_nonneg _) M0
    · rw [abs_zero]; positivity) (by
    intro p hp
    dsimp only [g]
    split
    · rename_i q
      rw [wave,if_neg (fun k => hp ⟨k,q.1,q.2.le⟩),mul_zero]
    · rfl)
  refine ⟨a,?_⟩
  change _ = ∫ p, g p
  rw [←e]
  refine Eq.trans ?_ (unfold_integral G h (Φ := fun w => g (along G i w)) (mg.comp (tube G i).symm.continuous.measurable) j)
  have mp : AEStronglyMeasurable (fun x => u x*B.single i hi b x) (Measure.map S.project (SurfaceGroup.skyArea.restrict (h.cell G.loops))) := I.1
  refine (integral_map S.project_cont.measurable.aemeasurable mp).trans ?_
  refine integral_congr_ae (.of_forall fun v => ?_)
  change u (S.project v)*B.single i hi b (S.project v) = _
  obtain ⟨J,U,hU,z⟩ := layer_finite G h.discrete i v
  have fin : (Function.support fun γ : S.Δ => layer G i 0 b (γ • v)).Finite :=
    J.finite_toSet.subset fun γ hγ => by_contra fun n => hγ (z v (mem_of_mem_nhds hU) γ n 0 ⟨le_rfl,(G.positive i).le⟩ b)
  rw [layer_sum G H B i hi b 0 v,←tsum_eq_finsum fin,←tsum_mul_left]
  refine tsum_congr fun γ => ?_
  have p : S.project (tube G i (along G i (γ • v))) = S.project v := by
    change S.project (tube G i ((tube G i).symm _)) = _
    rw [(tube G i).apply_symm_apply]
    exact ((S.project_eq _ _).mpr ⟨γ,rfl⟩).symm
  simp only [layer,zero_add,g,Function.comp_apply,p,mul_ite,mul_zero]

/-- The gradient of a layer, tested against another gradient. -/
theorem layer_energy {f j b : Spline.Field} (d : Divergence f j b) {U : V → ℝ} {w : V} (hU : DifferentiableAt ℝ U w)
    (h1 : (along G i w).2 ≠ 0) (h2 : (along G i w).2 ≠ l i) :
    cometric w (fderiv ℝ U w) (fderiv ℝ (layer G i 0 f) w) =
      if (along G i w).2 ∈ Ico 0 (l i) then
        (1+(along G i w).1^2)*slope j (along G i w).1*fderiv ℝ (U ∘ tube G i) (along G i w) (1,0) else 0 := by
  have _ := h
  have back : tube G i (along G i w) = w := (tube G i).apply_symm_apply w
  have c : Continuous fun w => (along G i w).2 := continuous_snd.comp (tube G i).symm.continuous
  split
  · rename_i m
    have near : ∀ᶠ z in 𝓝 (along G i w), (layer G i 0 f ∘ tube G i) z = wave f z.1 := by
      have o : (along G i w).2 ∈ Ioo 0 (l i) := ⟨lt_of_le_of_ne m.1 (Ne.symm h1),m.2⟩
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds o)] with z hz
      have e : along G i (tube G i z) = z := (tube G i).symm_apply_apply z
      change layer G i 0 f (tube G i z) = _
      rw [layer,e,if_pos ⟨le_of_lt hz.1,by rw [zero_add]; exact hz.2⟩]
    have k : HasFDerivAt (layer G i 0 f ∘ tube G i) (slope j (along G i w).1 • ContinuousLinearMap.fst ℝ ℝ ℝ) (along G i w) :=
      ((wave_smooth d _).1.comp_hasFDerivAt (along G i w) hasFDerivAt_fst).congr_of_eventuallyEq near
    have g := (layer_smooth G i 0 d h1 (by rwa [zero_add])).differentiableAt le_rfl
    have t := tube_cometric G i (along G i w) (u := U) (g := layer G i 0 f) (by rwa [back]) (by rwa [back]) k
    rwa [back] at t
  · rename_i m
    have o : (along G i w).2 ∈ (Icc 0 (l i))ᶜ := fun q => m ⟨q.1,lt_of_le_of_ne q.2 h2⟩
    have near : layer G i 0 f =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [c.continuousAt.preimage_mem_nhds (isClosed_Icc.isOpen_compl.mem_nhds o)] with z hz
      exact if_neg fun q => hz ⟨q.1,by have := q.2.le; rwa [zero_add] at this⟩
    rw [near.fderiv_eq,fderiv_const_apply,cometric_zero]

/-- Almost every point is off all seams. -/
theorem seam_null : ∀ᵐ v ∂(SurfaceGroup.skyArea.restrict (h.cell G.loops)), ∀ γ : S.Δ,
    (along G i (γ • v)).2 ≠ 0 ∧ (along G i (γ • v)).2 ≠ l i := by
  haveI := h.discrete.plane
  haveI := group_countable S.Δ V
  haveI := G.area_invariant
  refine ae_restrict_of_ae (ae_all_iff.mpr fun γ => ?_)
  have line (c : ℝ) : ∀ᵐ v ∂SurfaceGroup.skyArea, (along G i (γ • v)).2 ≠ c := by
    have a : ∀ᵐ p ∂(volume : Measure V), p.2 ≠ c := by
      rw [ae_iff,Measure.volume_eq_prod ℝ ℝ]
      have : {p : ℝ × ℝ | ¬p.2 ≠ c} = univ ×ˢ {c} := by ext; simp
      rw [this,Measure.prod_prod]; simp
    have q : MeasurePreserving (along G i) SurfaceGroup.skyArea volume :=
      (tube_area G i).symm (tube G i).toMeasurableEquiv
    have r : MeasurePreserving (fun v : V => γ • v) SurfaceGroup.skyArea SurfaceGroup.skyArea :=
      ⟨(continuous_const_smul γ).measurable,Measure.ext fun _ hT =>
        (Measure.map_apply (continuous_const_smul γ).measurable hT).trans (G.shift_area (G.rotate γ) (MulAction.surjective γ) hT)⟩
    exact (q.comp r).quasiMeasurePreserving.ae a
  exact (line 0).and (line (l i))

open Classical in
/-- The energy of a tube function against a test function. -/
theorem unfold_energy {u : S.Point → ℝ} (hu : Tame S u) {f j b : Spline.Field} (d : Divergence f j b) :
    Integrable (fun p : V => if p.2 ∈ Ico 0 (l i) then
      (1+p.1^2)*slope j p.1*fderiv ℝ ((u ∘ S.project) ∘ tube G i) p (1,0) else 0) volume ∧
    h.form G.loops u (B.single i hi f) =
      ∫ p : V, if p.2 ∈ Ico 0 (l i) then (1+p.1^2)*slope j p.1*fderiv ℝ ((u ∘ S.project) ∘ tube G i) p (1,0) else 0 := by
  let g : V → ℝ := fun p => if p.2 ∈ Ico 0 (l i) then (1+p.1^2)*slope j p.1*fderiv ℝ ((u ∘ S.project) ∘ tube G i) p (1,0) else 0
  have mg : Measurable g := Measurable.ite (measurable_snd measurableSet_Ico)
    (((by fun_prop : Measurable fun p : V => 1+p.1^2).mul ((slope_cont d).measurable.comp measurable_fst)).mul
      (measurable_fderiv_apply_const ℝ _ _)) measurable_const
  have K : IsCompact (band ×ˢ Icc 0 (l i)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := gradient_bound (cylinder_tame G h i hu) K
  obtain ⟨M,hM⟩ := K.exists_bound_of_continuousOn (f := fun p : V => (1+p.1^2)*slope j p.1)
    ((by fun_prop : Continuous fun p : V => 1+p.1^2).mul ((slope_cont d).comp continuous_fst)).continuousOn
  obtain ⟨a,I,e⟩ := period_integrable G h i mg (C := M*C) (by
    intro p hp
    have M0 : 0 ≤ M := (norm_nonneg _).trans (hM p hp)
    have C0 : 0 ≤ C := (norm_nonneg _).trans (hC p hp)
    dsimp only [g]
    split
    · rw [abs_mul]
      refine mul_le_mul (hM p hp) ?_ (abs_nonneg _) M0
      have := (fderiv ℝ ((u ∘ S.project) ∘ tube G i) p).le_opNorm (1,0)
      rw [show ‖((1,0):V)‖ = 1 by simp [Prod.norm_def],mul_one] at this
      exact this.trans (hC p hp)
    · rw [abs_zero]; positivity) (by
    intro p hp
    dsimp only [g]
    split
    · rename_i q
      rw [slope,if_neg (fun k => hp ⟨k,q.1,q.2.le⟩)]; simp
    · rfl)
  refine ⟨a,?_⟩
  change _ = ∫ p, g p
  rw [←e]
  refine Eq.trans ?_ (unfold_integral G h (Φ := fun w => g (along G i w)) (mg.comp (tube G i).symm.continuous.measurable) I)
  refine integral_congr_ae ?_
  filter_upwards [seam_null G h i,h.almost G.loops hu.differentiable] with v seam du
  obtain ⟨J,near,out,diff⟩ := layer_local G h.discrete H B i hi d v 0 ⟨le_rfl,(G.positive i).le⟩
    (fun γ => by rw [zero_add]; exact seam γ)
  have inv (γ : S.Δ) : (u ∘ S.project) ∘ (Riemann.shift G.chart (G.rotate γ)) = u ∘ S.project := by
    funext q; exact congrArg u ((S.project_eq _ _).mpr ⟨γ⁻¹,inv_smul_smul γ q⟩)
  have dγ (γ : S.Δ) : DifferentiableAt ℝ (u ∘ S.project) (γ • v) := by
    have a : DifferentiableAt ℝ (u ∘ S.project) (Riemann.shift G.chart (G.rotate γ⁻¹) (γ • v)) := by
      rw [←G.smul_shift,inv_smul_smul]; exact du
    have := a.comp (γ • v) (deriv_shift G.chart (G.rotate γ⁻¹) (γ • v)).differentiableAt
    rwa [inv] at this
  have term (γ : S.Δ) : cometric v (grad S u v) (fderiv ℝ (fun w => layer G i 0 f (γ • w)) v) = g (along G i (γ • v)) := by
    have a := layer_energy G h i d (dγ γ) (seam γ).1 (seam γ).2
    have l1 := (layer_smooth G i 0 d (seam γ).1 (by rw [zero_add]; exact (seam γ).2)).differentiableAt le_rfl
    have D := deriv_shift G.chart (G.rotate γ) v
    have e1 : grad S u v = (fderiv ℝ (u ∘ S.project) (γ • v)).comp (differential G.chart (G.rotate γ) v) := by
      have := HasFDerivAt.comp v (g := u ∘ S.project) (f := Riemann.shift G.chart (G.rotate γ)) (dγ γ).hasFDerivAt D
      rw [inv] at this; exact this.fderiv
    have e2 : fderiv ℝ (fun w => layer G i 0 f (γ • w)) v = (fderiv ℝ (layer G i 0 f) (γ • v)).comp (differential G.chart (G.rotate γ) v) :=
      (HasFDerivAt.comp v (g := layer G i 0 f) (f := Riemann.shift G.chart (G.rotate γ)) l1.hasFDerivAt D).fderiv
    rw [e1,e2]
    refine (G.cometric_move (G.rotate γ) v _ _).trans ?_
    exact a
  have zero (γ : S.Δ) (hγ : γ ∉ J) : g (along G i (γ • v)) = 0 := by
    rw [←term γ]
    have : (fun w => layer G i 0 f (γ • w)) =ᶠ[𝓝 v] fun _ => 0 := out γ hγ
    rw [this.fderiv_eq,fderiv_const_apply,cometric_zero]
  have total : grad S (B.single i hi f) v = ∑ γ ∈ J, fderiv ℝ (fun w => layer G i 0 f (γ • w)) v :=
    near.fderiv_eq.trans (fderiv_sum fun γ _ => (diff γ).differentiableAt le_rfl)
  rw [tsum_eq_sum zero,density,total]
  have lin : cometric v (grad S u v) (∑ γ ∈ J, fderiv ℝ (fun w => layer G i 0 f (γ • w)) v) =
      ∑ γ ∈ J, cometric v (grad S u v) (fderiv ℝ (fun w => layer G i 0 f (γ • w)) v) := by
    exact cometric_sum v _ J _
  exact lin.trans (Finset.sum_congr rfl fun γ _ => term γ)

#print axioms unfold_mass
#print axioms unfold_energy
end
end Klein.Fuchs
