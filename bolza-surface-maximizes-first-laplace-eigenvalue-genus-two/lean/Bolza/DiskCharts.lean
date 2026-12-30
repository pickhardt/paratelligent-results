import FrameLift
import RealPrimitivePull
import RealAreaDensity

/-! An isometric disk is written in the affine chart at finite points
and in the reciprocal chart at infinity. The velocity is expressed in
the regular coordinate x, y or v at the evaluation point. -/
namespace Bolza.Geo.DiskCharts
open PeriodSym.Curve GeoProducts Quintic Filter Topology
noncomputable section

def coeff (ρ : Point → ℝ) (c : ℂ → Point) (v : ℂ → ℂ) (i : Fin 2) (z : ℂ) : ℂ :=
  rawOmega ρ i (c z) * (Real.sqrt (ρ (c z)) : ℂ) * v z

def Front (c : ℂ → Point) (v : ℂ → ℂ) (t : ℂ) : Prop :=
  ∃ x y : ℂ → ℂ, AnalyticAt ℂ x t ∧ AnalyticAt ℂ y t ∧
    ∀ᶠ z in 𝓝 t, y z ^ 2 = P (x z) ∧ c z = basePoint (base.aff (x z,y z)) ∧
      v z = if y z = 0 then deriv y z else deriv x z

def Back (c : ℂ → Point) (v : ℂ → ℂ) (t : ℂ) : Prop :=
  ∃ u w : ℂ → ℂ, AnalyticAt ℂ u t ∧ AnalyticAt ℂ w t ∧ u t = 0 ∧
    ∀ᶠ z in 𝓝 t, w z ^ 2 = base.rev (u z) ∧ c z = basePoint (base.inf (u z,w z)) ∧
      v z = if u z = 0 then deriv w z else deriv (fun s => (u s)⁻¹) z

end
end Bolza.Geo.DiskCharts
