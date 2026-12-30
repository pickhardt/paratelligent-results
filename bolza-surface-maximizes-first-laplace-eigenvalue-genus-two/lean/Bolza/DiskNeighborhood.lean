import DiskMetric
import DiskLift
import RealCurveCharts

/-! A centered disk patch contains an open neighborhood in the
compact surface, also when the center lies over a branch value. -/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve Quintic Metric Set Filter Topology DiskCharts
noncomputable section
attribute [local instance] SheetArea.pointSpace SheetArea.curveSpace SheetArea.curveBorel
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable {ρ : Point → ℝ} (m : HyperbolicData ρ)

private theorem chart_neighborhood (x : Point) {S : Set Coord} (j : Bool)
    (F : S → base.Curve) (ho : IsOpenMap F)
    (hc : ∀ v : S, Coordinates j (basePoint (F v)) v.val)
    (w : S) (e : basePoint (F w) = x) :
    ∃ U : Set Point, MeasurableSet U ∧ x ∈ U ∧ U ⊆ m.cover x '' PeriodDisk.patch ∧
      IsOpen (basePoint ⁻¹' U) := by
  have hw : Coordinates j (m.cover x 0) w.val := by rw [m.center,← e]; exact hc w
  obtain ⟨f,a,b,l⟩ := section_at (m.charts x 0 (by simp)) (m.regular x) hw
  have near : PeriodDisk.patch ∈ 𝓝 (f w.val) := by
    rw [b]
    exact closedBall_mem_nhds _ PeriodDisk.radius_pos
  have h : ∀ᶠ v : S in 𝓝 w, basePoint (F v) ∈ m.cover x '' PeriodDisk.patch := by
    have t : Tendsto (Subtype.val : S → Coord) (𝓝 w) (𝓝 w.val) :=
      continuous_subtype_val.continuousAt.tendsto
    filter_upwards [t.eventually l,t.eventually (a.continuousAt.eventually near)] with v hv hu
    exact ⟨f v.val,hu,hv _ (hc v)⟩
  obtain ⟨V,hV,oV,wV⟩ := _root_.mem_nhds_iff.mp h
  have o := ho V oV
  refine ⟨basePoint.symm ⁻¹' (F '' V),SheetArea.basePoint_symm_measurable o.measurableSet,
    ⟨w,wV,basePoint.eq_symm_apply.mpr e⟩,?_,?_⟩
  · rintro y ⟨v,hv,eq⟩
    rw [← basePoint.eq_symm_apply.mp eq]
    exact hV hv
  · simpa [preimage_preimage,Function.comp_def] using o

theorem neighborhood (x : Point) :
    ∃ U : Set Point, MeasurableSet U ∧ x ∈ U ∧ U ⊆ m.cover x '' PeriodDisk.patch ∧
      IsOpen (Quintic.basePoint ⁻¹' U) := by
  cases x with
  | none =>
    exact m.chart_neighborhood none true base.back base.back_open.isOpenMap
      (fun v => basePoint_infinite _ v.property) ⟨(0,0),by simp [locusOf,rev]⟩
      (by simp [back,Quintic.inf,basePoint_none])
  | some p =>
    exact m.chart_neighborhood (some p) false base.front base.front_open.isOpenMap
      (fun v => basePoint_finite _ v.property) ⟨(p.x,p.y),p.equation⟩
      (by rw [front_some]; rfl)

#print axioms neighborhood
end
end Bolza.Geo.HyperbolicData
