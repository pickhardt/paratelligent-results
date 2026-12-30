import NPull
import APathForm
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The gradient of a competitor is local
The squared gradient is a measurable function on the surface. It vanishes almost
everywhere on each level set and satisfies the chain rule. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive.Lifted Pants.Weave.Paving
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-- The zeros of a function at which its derivative does not vanish are countable. -/
theorem isolated_zeros {u : ℝ → ℝ} : {x | u x = 0 ∧ DifferentiableAt ℝ u x ∧ deriv u x ≠ 0}.Countable := by
  let Z := {x | u x = 0 ∧ DifferentiableAt ℝ u x ∧ deriv u x ≠ 0}
  haveI : DiscreteTopology Z := by
    refine discreteTopology_subtype_iff.mpr fun x hx => ?_
    have n := hx.2.1.hasDerivAt.eventually_ne hx.2.2 (c := 0)
    rw [inf_principal_eq_bot]
    filter_upwards [n] with y hy hz using hy hz.1
  haveI : Countable Z := countable_of_Lindelof_of_discrete
  exact Z.to_countable

/-- At almost every zero of a locally Lipschitz function the gradient vanishes. -/
theorem level_null {U : V → ℝ} (h : LocallyLipschitz U) : ∀ᵐ p ∂(volume : Measure V), U p = 0 → fderiv ℝ U p = 0 := by
  have md : MeasurableSet {p | DifferentiableAt ℝ U p} := measurableSet_of_differentiableAt ℝ U
  have m0 : MeasurableSet {p | U p = 0} := h.continuous.measurable (measurableSet_singleton 0)
  have mg (v : V) : MeasurableSet {p | fderiv ℝ U p v ≠ 0} :=
    (measurable_fderiv_apply_const ℝ U v) (measurableSet_singleton 0).compl
  let A (v : V) : Set V := {p | U p = 0} ∩ {p | DifferentiableAt ℝ U p} ∩ {p | fderiv ℝ U p v ≠ 0}
  have mA (v : V) : MeasurableSet (A v) := (m0.inter md).inter (mg v)
  have n2 : volume (A (0,1)) = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ,Measure.measure_prod_null (mA _)]
    refine .of_forall fun x => (isolated_zeros (u := fun t => U (x,t))).mono ?_ |>.measure_zero _
    rintro t ⟨⟨a,b⟩,c⟩
    have g : HasDerivAt (fun t : ℝ => ((x,t):V)) (0,1) t := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have k := (show DifferentiableAt ℝ U (x,t) from b).hasFDerivAt.comp_hasDerivAt t g
    exact ⟨a,k.differentiableAt,by rw [show deriv (fun t => U (x,t)) t = _ from k.deriv]; exact c⟩
  have n1 : volume (A (1,0)) = 0 := by
    have s : (volume : Measure V) = Measure.map Prod.swap volume := by
      rw [Measure.volume_eq_prod ℝ ℝ,Measure.prod_swap]
    rw [s,Measure.map_apply measurable_swap (mA _),Measure.volume_eq_prod ℝ ℝ,Measure.measure_prod_null (measurable_swap (mA _))]
    refine .of_forall fun t => (isolated_zeros (u := fun x => U (x,t))).mono ?_ |>.measure_zero _
    rintro x ⟨⟨a,b⟩,c⟩
    have g : HasDerivAt (fun x : ℝ => ((x,t):V)) (1,0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have k := (show DifferentiableAt ℝ U (x,t) from b).hasFDerivAt.comp_hasDerivAt x g
    exact ⟨a,k.differentiableAt,by rw [show deriv (fun x => U (x,t)) x = _ from k.deriv]; exact c⟩
  filter_upwards [compl_mem_ae_iff.mpr n1,compl_mem_ae_iff.mpr n2,gradient_ae h] with p h1 h2 hd z
  have e1 : fderiv ℝ U p (1,0) = 0 := by_contra fun c => h1 ⟨⟨z,hd⟩,c⟩
  have e2 : fderiv ℝ U p (0,1) = 0 := by_contra fun c => h2 ⟨⟨z,hd⟩,c⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [covector_apply,e1,e2]; simp

variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Loops S l) (h : Closed S)

/-- The squared gradient at a point of the surface. -/
def energyDensity (S : SurfaceGroup) (u : S.Point → ℝ) (x : S.Point) : ℝ := density S u u (S.plane.symm (S.rep x))

include G in
theorem density_project (u : S.Point → ℝ) (v : V) : energyDensity S u (S.project v) = density S u u v := by
  have e : S.project (S.plane.symm (S.rep (S.project v))) = S.project v := by
    unfold SurfaceGroup.project; rw [S.plane.apply_symm_apply,S.cls_rep]
  obtain ⟨γ,hγ⟩ := (S.project_eq _ _).mp e.symm
  rw [energyDensity,←hγ,density_move G]

include h

theorem cell_injective : InjOn S.project (h.cell G) := by
  intro v hv w hw q
  obtain ⟨γ,hγ⟩ := (S.project_eq _ _).mp q
  have := (h.cell_unique G v).unique (y₁ := γ) (y₂ := 1) (by rwa [hγ]) (by rwa [one_smul])
  rw [←hγ,this,one_smul]

theorem cell_image {A : Set V} (hA : MeasurableSet A) : MeasurableSet (S.project '' (A ∩ h.cell G)) := by
  haveI := h.hausdorff
  haveI : SecondCountableTopology S.Point :=
    (S.project_open.isQuotientMap S.project_cont S.project_onto).secondCountableTopology S.project_open
  exact (hA.inter (h.cell_measurable G)).image_of_continuousOn_injOn S.project_cont.continuousOn
    ((cell_injective G h).mono inter_subset_right)

include G in
theorem density_descends (u : S.Point → ℝ) : Measurable (energyDensity S u) := by
  intro T hT
  have e : energyDensity S u ⁻¹' T = S.project '' (density S u u ⁻¹' T ∩ h.cell G) := by
    ext x
    constructor
    · intro hx
      obtain ⟨v,rfl⟩ := S.project_onto x
      obtain ⟨γ,hγ,_⟩ := h.cell_unique G v
      have p : S.project (γ • v) = S.project v := ((S.project_eq _ _).mpr ⟨γ,rfl⟩).symm
      refine ⟨γ • v,⟨?_,hγ⟩,p⟩
      change density S u u (γ • v) ∈ T
      rw [←density_project G,p]; exact hx
    · rintro ⟨v,⟨hv,_⟩,rfl⟩
      change energyDensity S u (S.project v) ∈ T
      rw [density_project G]; exact hv
  rw [e]
  exact cell_image G h (density_measurable u u hT)

/-- A property holding almost everywhere in the plane holds on the surface. -/
theorem almost_surface {P : S.Point → Prop} (hP : ∀ᵐ v ∂(volume : Measure V), P (S.project v)) : ∀ᵐ x ∂h.area G, P x := by
  let μ := SurfaceGroup.skyArea.restrict (h.cell G)
  have a : μ {v | ¬P (S.project v)} = 0 := h.almost G hP
  let N := toMeasurable μ {v | ¬P (S.project v)}
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : μ N = 0 := (measure_toMeasurable _).trans a
  refine measure_mono_null (t := S.project '' (N ∩ h.cell G)) ?_ ?_
  · intro x hx
    obtain ⟨v,rfl⟩ := S.project_onto x
    obtain ⟨γ,hγ,_⟩ := h.cell_unique G v
    have p : S.project (γ • v) = S.project v := ((S.project_eq _ _).mpr ⟨γ,rfl⟩).symm
    refine ⟨γ • v,⟨subset_toMeasurable _ _ ?_,hγ⟩,p⟩
    change ¬P (S.project (γ • v))
    rw [p]; exact hx
  · rw [Closed.area,Measure.map_apply S.project_cont.measurable (cell_image G h mN),
      Measure.restrict_apply (S.project_cont.measurable (cell_image G h mN))]
    rw [Measure.restrict_apply mN] at hN
    refine measure_mono_null ?_ hN
    rintro v ⟨⟨w,⟨hw,cw⟩,e⟩,cv⟩
    have := cell_injective G h cw cv e
    subst this
    exact ⟨hw,cw⟩

def localForm : LocalForm (h.weak G) (h.area G) where
  density := energyDensity S
  energy u hu := by
    change h.form G u u = _
    refine Eq.trans ?_ (integral_map S.project_cont.measurable.aemeasurable (density_descends G h u).aestronglyMeasurable).symm
    exact integral_congr_ae (.of_forall fun v => (density_project G u v).symm)
  zero u hu := by
    apply almost_surface G h
    filter_upwards [level_null hu] with v hv z
    rw [density_project G,density,grad,hv z,cometric_zero]
  chain u hu _ f d hd cd := by
    have c : ContDiff ℝ 1 f := by
      rw [contDiff_one_iff_deriv]
      have e : deriv f = d := funext fun s => (hd s).deriv
      exact ⟨fun s => (hd s).differentiableAt,by rwa [e]⟩
    refine ⟨c.locallyLipschitz.comp hu,?_⟩
    apply almost_surface G h
    filter_upwards [gradient_ae hu] with v hv
    have k : grad S (f ∘ u) v = d (u (S.project v)) • grad S u v :=
      ((hd _).comp_hasFDerivAt v hv.hasFDerivAt).fderiv
    rw [density_project G,density_project G,density,k,cometric_smul,cometric_symm,cometric_smul,density]; ring

#print axioms localForm
end
end Klein.Fuchs
