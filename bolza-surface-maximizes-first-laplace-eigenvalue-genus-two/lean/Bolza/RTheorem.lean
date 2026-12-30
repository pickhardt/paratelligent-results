import RFamily
import RGlobal
import RHeat

/-! # The genus-two result with the classical hypotheses displayed

The period data, uniformization, scalar spectral resolution, octagon
model and diagonal heat kernel formulas are external hypotheses.
The intrinsic value and the equality case require no coherent choice
of uniformizations or eigenbases over the parameter space. -/
namespace Bolza.Geo
open Quasi Quasi.Surface PeriodSym.Curve
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 950000
set_option maxRecDepth 45000

def DiskExistence : Prop :=
  ∀ q : Quintic, ∃ t : UniformDisk q, Crossing.OrdinaryProjection q t.cover

def ScalarResolution : Prop :=
  ∀ (q : Quintic) (t : UniformDisk q), Crossing.OrdinaryProjection q t.cover →
    Nonempty (DiskBasis (area t.ν) t.cover)

theorem spectral_existence (disks : DiskExistence) (scalar : ScalarResolution) :
    SpectralExistence := by
  intro x
  obtain ⟨q,rfl⟩ := Quintic.onto x
  obtain ⟨t,o⟩ := disks q
  obtain ⟨v⟩ := scalar q t o
  exact ⟨_,q,t,v,rfl,o,rfl⟩

variable (b : UniformDisk Quintic.base) (mark : Quintic.base.Curve)
    (sides : Mirrors.Oct.Presentation (b.cover mark))
    (ob : Crossing.OrdinaryProjection Quintic.base b.cover)
    (u : DiskBasis (area b.ν) b.cover) (kernel : HeatKernel b u)
    (disks : DiskExistence) (scalar : ScalarResolution) (l : MarkedPeriods)
include sides ob kernel disks scalar l

theorem bolza (x : Moduli) :
    firstEigenvalue x ≤ firstEigenvalue Quintic.base.moduli ∧
    (firstEigenvalue x = firstEigenvalue Quintic.base.moduli ↔ x = Quintic.base.moduli) :=
  MarkedComparison.maximum b mark sides u kernel.trace ob l (spectral_existence disks scalar) x

/-- One central density works simultaneously for every competitor. -/
theorem bolza_stability :
    ∃ (ρ : Point → ℝ) (d : Density ρ), ∀ x : Moduli,
      (3.838886 ≤ firstEigenvalue x →
        ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed d x r ∧
          (r = 0 ↔ x = Quintic.base.moduli) ∧
          firstEigenvalue Quintic.base.moduli - firstEigenvalue x ≥ 0.0648*r^2) ∧
      (∀ ε : ℝ, ε ≤ 0.00000079484 →
        firstEigenvalue Quintic.base.moduli - firstEigenvalue x ≤ ε →
        ∃ r : ℝ, Deformed d x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
          r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli)) := by
  obtain ⟨D,⟨s⟩,o,h,eq⟩ :=
    spectral_family b mark sides u kernel.trace ob (spectral_existence disks scalar)
  refine ⟨_,s.original o,fun x => ?_⟩
  rw [← eq x,← eq Quintic.base.moduli]
  constructor
  · intro high
    obtain ⟨r,nn,size,rep,zero,drop⟩ := MarkedComparison.quantitative s o l h x high
    refine ⟨r,nn,size,rep,⟨zero,?_⟩,by linarith only [drop]⟩
    intro hx
    rw [hx] at drop
    nlinarith only [drop,sq_nonneg r,nn]
  · exact fun _ budget close => MarkedComparison.near s o l h x budget close

end
end Bolza.Geo
