import RInputs
import RTransfer
import RQuNormal

/-! # Pointwise stability on moduli space

Normalize the branch set and transfer the competitor's orthonormal
basis to that model. The resulting radius is realized in the original
moduli class, and the density is measured against the given central
uniformization. No choice of bases on other curves is required.
-/
namespace Bolza.Geo.MarkedComparison
open PeriodSym.Curve Quasi Quasi.Surface MeasureTheory
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 650000
set_option maxRecDepth 29000

variable {q : Quintic} (b : UniformDisk Quintic.base) (t : UniformDisk q)
    (ne : q.moduli ≠ Quintic.base.moduli)
    (mark : Quintic.base.Curve) (sides : Mirrors.Oct.Presentation (b.cover mark))
    (u : DiskBasis (area b.ν) b.cover) (trace : Thermal.DiskTrace b.ν b.cover u.lam)
    (ob : Crossing.OrdinaryProjection Quintic.base b.cover)
    (ot : Crossing.OrdinaryProjection q t.cover) (l : MarkedPeriods)
    (v : DiskBasis (area t.ν) t.cover) (high : 3.838886 ≤ v.lam 0)
include ne sides trace ob ot l high

theorem stability_measured :
    ∃ (ρ : Point → ℝ) (d : Density ρ) (r : ℝ),
      MeasurePreserving Quintic.basePoint (area b.ν) (SheetArea.measure ρ) ∧
      0 < r ∧ r < 0.032845 ∧ Deformed d q.moduli r ∧
      v.lam 0 - u.lam 0 ≤ -0.0648*r^2 := by
  obtain ⟨eq,n⟩ := chosen_spec q.moduli
  obtain ⟨t',v',ot',ev⟩ := transfer_basis t v ot eq.symm
  have ne' : (chosen q.moduli).moduli ≠ Quintic.base.moduli := by rwa [eq]
  have high' : 3.838886 ≤ v'.lam 0 := by rwa [ev]
  let k := (l.toBetti b rfl mark sides ob).toContour.classicalData
  obtain ⟨ρ,d,r,mp,p,s,h,loss⟩ := normalized_loss b t' n ne' mark sides u trace ob ot' k v' high'
  rw [eq] at h
  rw [ev] at loss
  exact ⟨ρ,d,r,mp,p,s,h,loss⟩

theorem stability :
    ∃ (ρ : Point → ℝ) (d : Density ρ) (r : ℝ),
      0 < r ∧ r < 0.032845 ∧ Deformed d q.moduli r ∧
      v.lam 0 - u.lam 0 ≤ -0.0648*r^2 := by
  obtain ⟨ρ,d,r,_,h⟩ := stability_measured b t ne mark sides u trace ob ot l v high
  exact ⟨ρ,d,r,h⟩

#print axioms stability_measured
#print axioms stability
end
end Bolza.Geo.MarkedComparison
