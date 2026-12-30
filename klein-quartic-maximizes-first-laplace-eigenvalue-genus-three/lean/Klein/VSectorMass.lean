import VSectorFubini
import VSectorGeom
import VSectorCalcIntegral

/-! Integrating the triangle cut out by the spectral trial
inequalities gives the exact mass on one chamber. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open Real MeasureTheory ComplexTest
open Column (t₀)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem sector_mass : hyperbolicPatch sector =
    ENNReal.ofReal (∫ φ in (0:ℝ)..t₀, 2*cutoff φ^2/(1-cutoff φ^2)) := by
  refine sector_fubini sector_compact cutoff (fun _ h => cutoff_bounds h) cutoff_cont ?_
  intro r hr φ h
  rw [sector_polar hr ⟨h.1,h.2.le⟩ h.2.ne]
  by_cases e : φ ≤ t₀
  · rw [cutoff_iff ⟨h.1.le,e⟩ hr.1.le hr.2]
  · simp [e]

theorem sector_area : hyperbolicPatch sector = ENNReal.ofReal (π/42) := by
  rw [sector_mass,cutoff_integral]

#print axioms sector_area
end
end Klein.Stability.Tiles.Triangulation.Hurwitz

