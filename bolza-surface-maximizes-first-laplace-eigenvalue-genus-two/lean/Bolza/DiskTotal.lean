import DiskMetric

/-! Totalize each disk map by its center outside the open disk.
The Borel claim follows from the two analytical coordinate descriptions.
Every metric assertion in the model compares only interior values. -/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve GeoProducts Quintic Metric Set Filter Topology DiskCharts
noncomputable section
attribute [local instance] SheetArea.pointSpace SheetArea.curveSpace SheetArea.curveBorel
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable {ρ : Point → ℝ} (m : HyperbolicData ρ)

private theorem local_cont {c : ℂ → Point} {v : ℂ → ℂ} {t : ℂ}
    (a : Front c v t ∨ Back c v t) : ContinuousAt (basePoint.symm ∘ c) t := by
  rcases a with ⟨x,y,hx,hy,h⟩|⟨x,y,hx,hy,_,h⟩
  · have e : ∀ᶠ z in 𝓝 t, (x z,y z) ∈ locusOf base.f := h.mono fun _ k => k.1
    have r := base.aff_continuous (x t,y t) e.self_of_nhds
    have l : ContinuousAt (base.aff ∘ fun z => (x z,y z)) t :=
      r.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨(hx.continuousAt.prodMk hy.continuousAt).tendsto,e⟩)
    apply l.congr_of_eventuallyEq
    filter_upwards [h] with z hz
    exact (congrArg basePoint.symm hz.2.1).trans (basePoint.symm_apply_apply _)
  · have e : ∀ᶠ z in 𝓝 t, (x z,y z) ∈ locusOf base.rev := h.mono fun _ k => k.1
    have r := base.inf_continuous (x t,y t) e.self_of_nhds
    have l : ContinuousAt (base.inf ∘ fun z => (x z,y z)) t :=
      r.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨(hx.continuousAt.prodMk hy.continuousAt).tendsto,e⟩)
    apply l.congr_of_eventuallyEq
    filter_upwards [h] with z hz
    exact (congrArg basePoint.symm hz.2.1).trans (basePoint.symm_apply_apply _)

open Classical in
def extend (x : Point) : ℂ → Point :=
  basePoint ∘ (ball (0:ℂ) 1).piecewise (basePoint.symm ∘ m.cover x) (fun _ => basePoint.symm x)

theorem interior (x : Point) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    m.extend x z = m.cover x z := by simp [extend,hz]

theorem measurable (x : Point) : Measurable (m.extend x) := by
  classical
  have h : ContinuousOn (basePoint.symm ∘ m.cover x) (ball (0:ℂ) 1) :=
    fun t ht => (local_cont (m.charts x t ht)).continuousWithinAt
  exact SheetArea.basePoint_measurable.comp
    (h.measurable_piecewise continuous_const.continuousOn measurableSet_ball)

theorem sys : PeriodDisk.BolzaSystole m.extend := by
  have e : PeriodDisk.displacements m.extend = PeriodDisk.displacements m.cover := by
    ext r
    constructor
    · rintro ⟨x,z,w,hz,hw,hne,h,rfl⟩
      rw [m.interior x hz,m.interior x hw] at h
      exact ⟨x,z,w,hz,hw,hne,h,rfl⟩
    · rintro ⟨x,z,w,hz,hw,hne,h,rfl⟩
      exact ⟨x,z,w,hz,hw,hne,by rwa [m.interior x hz,m.interior x hw],rfl⟩
  unfold PeriodDisk.BolzaSystole
  rw [e]
  exact m.systole

theorem patch (x : Point) (s : Set ℂ) (hs : MeasurableSet s) (h : s ⊆ ball (0:ℂ) 1)
    (hin : InjOn (m.extend x) s) :
    SheetArea.measure ρ (m.extend x '' s) = ∫⁻ z in s, PeriodDisk.areaDensity z := by
  have e : EqOn (m.extend x) (m.cover x) s := fun _ hz => m.interior x (h hz)
  rw [e.image_eq]
  apply m.area x s hs h
  intro z hz w hw he
  exact hin hz hw ((e hz).trans (he.trans (e hw).symm))

def disks : MonicDisks ρ where
  cover := m.extend
  center x := (m.interior x (z := 0) (by simp)).trans (m.center x)
  meas := m.measurable
  systole := m.sys
  area := m.patch
  φ := m.phase
  unit x _ := m.unit x
  f := m.form
  hol i x _ hz := (m.analytic i x hz).differentiableAt.differentiableWithinAt
  frame i x z hz := by rw [m.interior x hz]; exact m.frame i x z

#print axioms measurable
#print axioms sys
#print axioms patch
#print axioms disks
end
end Bolza.Geo.HyperbolicData
