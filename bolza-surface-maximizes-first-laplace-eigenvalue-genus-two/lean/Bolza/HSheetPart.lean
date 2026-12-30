import HSheetScale
import EighteenSphereBasis
import SeventeenCurve

/-! Local evaluation of the two global measurable square-root sheets.
The square root may jump across a cut. On an analytic graph the two
indicator functions still add pointwise to exactly its indicator. -/
namespace Bolza.Crossing.Stereo
open MeasureTheory Filter Topology Metric Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000

variable {Y : Geo.Quintic} {t : Y.Curve → ℂ}
local instance borelSpace (Y : Geo.Quintic) : BorelSpace Y.Curve := ⟨rfl⟩

theorem branch_base (b : Bool) (z : ℂ) : baseX Y (branch Y b z) = z := by
  have h : (if b then principal Y z else -principal Y z)^2 = Y.f z := by
    cases b <;> simp [principal_sq]
  rw [branch,lift,Y.aff_eq (z,if b then principal Y z else -principal Y z) h]
  rfl

theorem part_diffuse (t : Y.Curve → ℂ) (b : Bool) : NoAtoms (part t b) := by
  constructor
  intro x
  rw [part,Measure.map_apply (branch_meas Y b) (measurableSet_singleton x)]
  have h : (branch Y b) ⁻¹' {x} ⊆ {baseX Y x} := by
    intro z hz
    change branch Y b z = x at hz
    change z = baseX Y x
    rw [← hz,branch_base]
  exact measure_mono_null h ((withDensity_absolutelyContinuous volume
    (jacWeight t b)) (measure_singleton _))

theorem sheet_diffuse (t : Y.Curve → ℂ) : NoAtoms (sheetMeasure t) := by
  haveI := part_diffuse t true
  haveI := part_diffuse t false
  constructor
  intro x
  rw [sheetMeasure,Measure.add_apply,measure_singleton,measure_singleton,zero_add]

theorem graph_base {z w : ℂ} (h : w^2 = Y.f z) : baseX Y (Y.aff (z,w)) = z := by
  rw [Y.aff_eq (z,w) h]
  rfl

theorem graph_inj {y : ℂ → ℂ} {S : Set ℂ} (h : ∀ z ∈ S, y z ^ 2 = Y.f z) :
    InjOn (fun z => Y.aff (z,y z)) S := fun a ha b hb e =>
  (graph_base (h a ha)).symm.trans ((congrArg (baseX Y) e).trans (graph_base (h b hb)))

private theorem indicator_graph {y : ℂ → ℂ} {S : Set ℂ} {U : Set Y.Curve}
    (eq : (fun z => Y.aff (z,y z)) '' S = U)
    (h : ∀ z ∈ S, y z^2 = Y.f z ∧ y z ≠ 0) (t : Y.Curve → ℂ) (z : ℂ) :
    ((branch Y true) ⁻¹' U).indicator (jacWeight t true) z +
    ((branch Y false) ⁻¹' U).indicator (jacWeight t false) z =
      S.indicator (fun z => weight (t (Y.aff (z,y z)))) z := by
  classical
  have mem (b : Bool) (a : branch Y b z ∈ U) :
      z ∈ S ∧ Y.aff (z,y z) = branch Y b z := by
    rw [← eq] at a
    obtain ⟨v,hv,e⟩ := a
    have k : v = z := (graph_base (h v hv).1).symm.trans
      ((congrArg (baseX Y) e).trans (branch_base b z))
    subst v
    exact ⟨hv,e⟩
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    have hne : branch Y true z ≠ branch Y false z := by
      have p := principal_sq Y z
      have n : principal Y z ≠ 0 := fun e => (pow_ne_zero 2 (h z hz).2)
        ((h z hz).1.trans (p.symm.trans (by rw [e];norm_num)))
      change Y.aff (z,principal Y z) ≠ Y.aff (z,-principal Y z)
      rw [Y.aff_eq (z,principal Y z) p,Y.aff_eq (z,-principal Y z) (by simpa using p)]
      intro e
      have k : principal Y z = -principal Y z :=
        congrArg (fun a : Geo.Quintic.locusOf Y.f => a.val.2) (Option.some.inj e)
      exact n (CharZero.eq_neg_self_iff.mp k)
    have hu : Y.aff (z,y z) ∈ U := by rw [← eq]; exact ⟨z,hz,rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((h z hz).1.trans (principal_sq Y z).symm) with r|r
    · have e : Y.aff (z,y z) = branch Y true z := by rw [r]; rfl
      have a : z ∈ (branch Y true) ⁻¹' U := by rw [mem_preimage,← e];exact hu
      have b : z ∉ (branch Y false) ⁻¹' U := fun u => hne (e.symm.trans (mem false u).2)
      rw [indicator_of_mem a,indicator_of_not_mem b,add_zero,e]
      rfl
    · have e : Y.aff (z,y z) = branch Y false z := by rw [r]; rfl
      have a : z ∈ (branch Y false) ⁻¹' U := by rw [mem_preimage,← e];exact hu
      have b : z ∉ (branch Y true) ⁻¹' U := fun u => hne ((mem true u).2.symm.trans e)
      rw [indicator_of_mem a,indicator_of_not_mem b,zero_add,e]
      rfl
  · have n (b : Bool) : z ∉ (branch Y b) ⁻¹' U := fun u => hz (mem b u).1
    rw [indicator_of_not_mem hz,indicator_of_not_mem (n true),indicator_of_not_mem (n false),zero_add]

theorem sheet_graph (mt : Measurable (fun x => ‖t x‖))
    {y : ℂ → ℂ} {S : Set ℂ} {U : Set Y.Curve} (mS : MeasurableSet S) (mU : MeasurableSet U)
    (eq : (fun z => Y.aff (z,y z)) '' S = U)
    (h : ∀ z ∈ S, y z^2 = Y.f z ∧ y z ≠ 0) :
    sheetMeasure t U = ∫⁻ z in S, weight (t (Y.aff (z,y z))) := by
  classical
  rw [sheetMeasure,Measure.add_apply,part,part,
      Measure.map_apply (branch_meas Y true) mU,Measure.map_apply (branch_meas Y false) mU,
      withDensity_apply _ ((branch_meas Y true) mU),
      withDensity_apply _ ((branch_meas Y false) mU),
      ← lintegral_indicator ((branch_meas Y true) mU),
      ← lintegral_indicator ((branch_meas Y false) mU),
      ← lintegral_indicator mS,
      ← lintegral_add_left ((term_meas mt true).indicator ((branch_meas Y true) mU))]
  exact lintegral_congr (indicator_graph eq h t)

#print axioms sheet_diffuse
#print axioms sheet_graph
end
end Bolza.Crossing.Stereo
