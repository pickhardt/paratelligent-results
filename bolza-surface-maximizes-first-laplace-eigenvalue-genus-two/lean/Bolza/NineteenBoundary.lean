import NineteenSeam
import NineteenClamp
import NineteenLocalDisk

/-! # Full weighted sum on a neighborhood of a cutoff circle -/
namespace Bolza.Quasi.Surface
open Lens Filter Topology Radial
noncomputable section
set_option maxHeartbeats 1900000

def BoundarySum (t : Family) (F : ℂ → ℝ) : Prop :=
  ∃ (n : ℕ) (Z : Fin n → ℂ → ℂ) (e : Fin n → Axes),
    (∀ i, Nonempty (DiskMap (Z i) (Z i 0))) ∧
    (∑ i, capped (‖Z i 0‖^2)) ≠ 0 ∧
    ∀ᶠ w in 𝓝 (0:ℂ), F w =
      (∑ i, capped (‖Z i w‖^2) * (e i).raw t (Z i w)) / ∑ i, capped (‖Z i w‖^2)

theorem BoundarySum.smooth {t : Family} {F : ℂ → ℝ} (h : BoundarySum t F) :
    ContDiffAt ℝ 2 F 0 := by
  obtain ⟨n,Z,e,d,pos,eq⟩ := h
  apply Mixture.smooth
  exact ⟨n,(fun i w => (e i).raw t (Z i w)),(fun i w => capped (‖Z i w‖^2)),
    fun i => ((d i).some.raw (e i) t).1,
    fun i => capped_smooth.contDiffAt.comp (0:ℂ) (d i).some.radial.1,pos,eq⟩

#print axioms BoundarySum.smooth
end
end Bolza.Quasi.Surface
