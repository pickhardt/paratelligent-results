import RQuLoss
import OPair

/-! # Quadratic loss without a prescribed frame

Rotate the two disk systems independently. The central rotation fixes
the marked disk and leaves its probability area unchanged.
-/
namespace Bolza.Geo.MarkedComparison
open PeriodSym.Curve Quasi Quasi.Surface MeasureTheory Filter Topology
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 39000

variable {q : Quintic}

theorem normalized_loss (b : UniformDisk Quintic.base) (t : UniformDisk q)
    (normal : q.Normal) (ne : q.moduli ≠ Quintic.base.moduli)
    (mark : Quintic.base.Curve) (sides : Mirrors.Oct.Presentation (b.cover mark))
    (u : DiskBasis (area b.ν) b.cover) (trace : Thermal.DiskTrace b.ν b.cover u.lam)
    (ob : Crossing.OrdinaryProjection Quintic.base b.cover)
    (ot : Crossing.OrdinaryProjection q t.cover) (l : ClassicalPeriods)
    (v : DiskBasis (area t.ν) t.cover) (high : 3.838886 ≤ v.lam 0) :
    ∃ (ρ : Point → ℝ) (d : Density ρ) (r : ℝ),
      MeasurePreserving Quintic.basePoint (area b.ν) (SheetArea.measure ρ) ∧
      0 < r ∧ r < 0.032845 ∧ Deformed d q.moduli r ∧
      v.lam 0 - u.lam 0 ≤ -0.0648*r^2 := by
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
  let U : Crossing.Uniformized q.moduli := ⟨q,rfl,t.ν,t.prob,t.cover,t.centered,t.charts⟩
  let T : Crossing.Uniformized q.moduli :=
    ⟨q,rfl,t.framed.ν,t.framed.prob,t.framed.cover,t.framed.centered,t.framed.charts⟩
  have e : v.lam 0 = T.gap := (Crossing.DiskOps.first (M:=U) v.spectralData).trans t.framed_gap.symm
  rw [e,e₀]
  rw [e] at high
  have src : Crossing.OrdinaryProjection B.Y B.cover :=
    (Crossing.ordinary_iff_forward B.centered).mpr ((ob.forward b.centered).turn a)
  have tgt : Crossing.AlgebraicDisks T := t.framed_forward (ot.forward t.centered)
  have exists_basis : Nonempty (DiskBasis (area T.ν) T.cover) := by
    change Nonempty (DiskBasis (area t.ν) t.framed.cover)
    obtain ⟨r,hr,eq⟩ := t.framed_rotation
    rw [eq]
    exact ⟨v.orient hr⟩
  obtain ⟨w⟩ := exists_basis
  exact loss (B:=B) rfl s src l T normal t.framed_meas tgt w ne high

#print axioms normalized_loss
end
end Bolza.Geo.MarkedComparison
