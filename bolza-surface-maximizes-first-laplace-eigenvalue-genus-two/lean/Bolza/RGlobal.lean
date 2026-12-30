import RModuli
import RFinal
import RQuant

/-! # Pointwise, intrinsic and quantitative genus-two comparison
Only one Bolza marking is fixed. Each competitor can have any monic
quintic equation and its own choice of charts, area and eigenbasis. -/
namespace Bolza.Geo.MarkedComparison
open Quasi Quasi.Surface MeasureTheory Filter Topology PeriodSym.Curve
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 13000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 42000

variable {q : Quintic} (b : UniformDisk Quintic.base)
    (mark : Quintic.base.Curve) (sides : Mirrors.Oct.Presentation (b.cover mark))
    (u : DiskBasis (area b.ν) b.cover) (trace : Thermal.DiskTrace b.ν b.cover u.lam)
    (ob : Crossing.OrdinaryProjection Quintic.base b.cover) (l : MarkedPeriods)

include sides trace in
theorem location : |u.lam 0 - Bolza.center| ≤ 0.000000464 := by
  obtain ⟨a,ha,fix,meas⟩ := orient_at b.centered b.charts mark
  let B := b.orientedBase ha
  have side : Mirrors.Oct.Presentation (turnCharts b.cover a mark) := by rwa [fix]
  let s : CentralSpectral B := {
    mark := mark
    sides := side
    res := (u.orient ha).spectralData
    trace := Layout.rotate_trace ha trace
    meas := by
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) one_pos] with z hz
      exact meas z hz
  }
  have e₀ : u.lam 0 = B.gap := Crossing.DiskOps.first (M:=B) s.res
  rw [e₀]
  exact s.inputs.octagon.tight

include sides trace ob l

theorem strict (t : UniformDisk q) (ot : Crossing.OrdinaryProjection q t.cover)
    (v : DiskBasis (area t.ν) t.cover) (ne : q.moduli ≠ Quintic.base.moduli) :
    v.lam 0 < u.lam 0 := by
  obtain ⟨eq,n⟩ := chosen_spec q.moduli
  obtain ⟨t',v',ot',ev⟩ := transfer_basis t v ot eq.symm
  rw [← ev]
  exact strict_pair b t' n (by rwa [eq]) mark sides u trace ob ot' l v'

theorem pair (t : UniformDisk q) (ot : Crossing.OrdinaryProjection q t.cover)
    (v : DiskBasis (area t.ν) t.cover) :
    v.lam 0 ≤ u.lam 0 ∧ (v.lam 0 = u.lam 0 ↔ q.moduli = Quintic.base.moduli) := by
  by_cases e : q.moduli = Quintic.base.moduli
  · have k := same_eigenvalue b t u v ob ot e
    exact ⟨k.le,iff_of_true k e⟩
  · have k := strict b mark sides u trace ob l t ot v e
    exact ⟨k.le,iff_of_false k.ne e⟩

theorem maximum (existence : SpectralExistence) (x : Moduli) :
    firstEigenvalue x ≤ firstEigenvalue Quintic.base.moduli ∧
    (firstEigenvalue x = firstEigenvalue Quintic.base.moduli ↔ x = Quintic.base.moduli) := by
  obtain ⟨r,q,t,v,rfl,ot,rfl⟩ := existence x
  rw [t.first ot v,b.first ob u]
  exact pair b mark sides u trace ob l t ot v

theorem close_pair (t : UniformDisk q) (ot : Crossing.OrdinaryProjection q t.cover)
    (v : DiskBasis (area t.ν) t.cover) (ne : q.moduli ≠ Quintic.base.moduli)
    {ε : ℝ} (budget : ε ≤ 0.00000079484) (close : u.lam 0 - v.lam 0 ≤ ε) :
    ∃ (ρ : Point → ℝ) (d : Density ρ) (r : ℝ),
      MeasurePreserving Quintic.basePoint (area b.ν) (SheetArea.measure ρ) ∧
      0 < r ∧ r < 0.032845 ∧ Deformed d q.moduli r ∧ r ≤ Real.sqrt (ε/0.0648) := by
  have low := (abs_le.mp (location b mark sides u trace)).1
  unfold Bolza.center at low
  have high : 3.838886 ≤ v.lam 0 := by linarith only [budget,close,low]
  obtain ⟨ρ,d,r,mp,pos,size,rep,drop⟩ := stability_measured b t ne mark sides u trace ob ot l v high
  exact ⟨ρ,d,r,mp,pos,size,rep,Real.le_sqrt_of_sq_le
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 0.0648)).mpr (by linarith only [close,drop]))⟩

end
end Bolza.Geo.MarkedComparison
