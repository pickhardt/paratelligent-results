import PeriodSymCurve
import PeriodSymHodge
import PeriodSymDimension

/-! Geometric data for the Bolza derivative. The action on products,
their independence and their relative norms all follow from the chart.
The three cup identities use the unprojected Beltrami products. -/
namespace Bolza.PeriodSym
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000
variable {H U V Y W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup W] [Module ℝ W]

/-- The parameter h corresponds to q by h = conjugate(q)/ρ.
This is a real-linear isometry with the area normalization used here. -/
structure Surface (d : PeriodHodge H U V Y W) where
  Q : Type
  [qg : NormedAddCommGroup Q]
  [qs : InnerProductSpace ℂ Q]
  chart : Curve.Chart Q
  mass : Mass chart.products
  toForm : H ≃ₗᵢ[ℝ] chart.products.space
  first : ∀ h, d.cup (d.eta 0) (d.M h (d.eta 0)) = ⟪(toForm h : Q),chart.x⟫_ℂ
  cross : ∀ h, d.cup (d.eta 0) (d.M h (d.eta 1)) = ⟪(toForm h : Q),chart.y⟫_ℂ
  last : ∀ h, d.cup (d.eta 1) (d.M h (d.eta 1)) = ⟪(toForm h : Q),chart.z⟫_ℂ

namespace Surface
variable {d : PeriodHodge H U V Y W} (a : Surface d)
attribute [local instance] Surface.qg Surface.qs

include a in
theorem dimension : Module.finrank ℝ H = 6 := a.mass.dimension a.toForm

variable (parseval : ∀ v : V, v ∈ d.K →
  ‖v‖^2 = ‖d.cup (d.eta 0) v‖^2 + ‖d.cup (d.eta 1) v‖^2)

def hodge : HodgeProducts d where
  Q := a.Q
  products := a.chart.products
  mass := a.mass
  parseval := parseval
  expansion := by
    intro h
    obtain ⟨u,v,w,hq⟩ := a.chart.products.expand (a.toForm h)
    refine ⟨u,v,w,?_⟩
    dsimp only
    rw [← hq]
    exact ⟨a.toForm.norm_map h,a.first h,a.cross h,a.last h⟩

def evidence : Evidence d.L := (a.hodge parseval).evidence

#print axioms dimension
#print axioms evidence
end Surface
end
end Bolza.PeriodSym
