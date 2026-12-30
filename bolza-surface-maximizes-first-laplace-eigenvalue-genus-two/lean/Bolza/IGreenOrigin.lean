import IGreenDensity
import HSheetNorm

/-! # The central surface with the fixed labels of the period model

At the origin of each disk the velocity and the infinitesimal
isometry determine the sheet density. This suffices to recover the
area on the entire curve, including the assertion that infinity has
zero area.
-/
namespace Bolza.Geo.SharedDisk
open MeasureTheory Crossing PeriodSym.Curve GeoProducts Quintic DiskCharts Metric
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 22000

variable {B : Uniformized Quintic.base.moduli} (e : B.Y = Quintic.base)
    {ρ : Point → ℝ} (v : Point → ℂ → ℂ)

def named (B : Uniformized Quintic.base.moduli) (e : B.Y = Quintic.base)
    (x : Point) (z : ℂ) := pointEquiv e (B.cover ((pointEquiv e).symm x) z)

theorem origin (x : B.Y.Curve) :
    named B e (pointEquiv e x) = pointEquiv e ∘ B.cover x := by
  funext z
  simp [named]

theorem center (x : Point) : named B e x 0 = x := by
  rw [named,B.centered.center,Equiv.apply_symm_apply]

variable (g : ∀ x, Front (named B e x) (v x) 0 ∨ Back (named B e x) (v x) 0)
    (iso : ∀ x, Real.sqrt (ρ x) * ‖v x 0‖ = 2)

include g in
theorem regular : Forward B.Y B.cover := by
  apply forward e (v ∘ pointEquiv e)
  intro x
  rw [Function.comp_apply,← origin e]
  exact g _

include g iso in
theorem area (s : Set Point) : SheetArea.measure ρ s =
    (ENNReal.ofReal (4*Real.pi) • B.ν : Measure B.Y.Curve) ((pointEquiv e).symm '' s) := by
  have r : B.SheetCharts (Forward.factor B.cover) :=
    Forward.regular B.centered (regular e v g)
  rw [B.sheetMeasure_of_charts r]
  apply sheets
  intro x hx
  apply scale e x (v:=v (pointEquiv e x))
  · rw [← origin e]
    exact g _
  · rwa [B.centered.center]
  · exact iso _

#print axioms regular
#print axioms area
end
end Bolza.Geo.SharedDisk
