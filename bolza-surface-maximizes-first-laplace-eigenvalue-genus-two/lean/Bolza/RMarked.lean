import RBetti
import OSplit

/-! # Analytic facts supplied by the marked disk
Here a single choice of uniformization provides the dimension bound and
a density supporting the energy identity. No eigenbasis enters. -/
namespace Bolza.Geo
open PeriodSym.Curve Quasi Quasi.Surface SmoothH1
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 850000
set_option maxRecDepth 40000

theorem UniformDisk.analytic_data {q : Quintic} (b : UniformDisk q) (e : q = Quintic.base)
    (mark : q.Curve) (sides : Mirrors.Oct.Presentation (b.cover mark))
    (o : Crossing.OrdinaryProjection q b.cover) :
    BettiBound ∧ ∃ (ρ : Point → ℝ) (d : Density ρ), Energy d := by
  subst q
  obtain ⟨_,_,_,_,ρ,m,u,_,_⟩ := splitting_gauge b mark sides o
  exact ⟨b.betti o mark sides,ρ,m.density,u⟩

#print axioms UniformDisk.analytic_data
end
end Bolza.Geo
