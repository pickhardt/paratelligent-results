import PVReference
import PVSakurai
import FRestricted
/-! # Classical rigidity for the unsigned cut, without deformation hypotheses -/
namespace Klein.Hexagonal.Poisson
open Stability.Tiles.Triangulation Stability.Tiles.Triangulation.Standard
open Stability.Tiles.Triangulation.Standard.Broken
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 45000
variable {Y K : Type} [MetricSpace Y] [MetricSpace K] {u : UpperUniformization}
open KleinMap Tubes
variable {p : Marking} {ℓ : ℝ}

theorem rigid (a : Calculus K) (s : Reference a) (k : KleinPresentation K)
    (d : Calculus Y) (e : Y ≃ᵢ Glued p) (h : FootData p)
    (sys : SystolicBound Y ℓ) (b : Sakurai Y ℓ) :
    d.eigenvalue ≤ a.eigenvalue ∧
      (d.eigenvalue = a.eigenvalue ↔ Nonempty (Y ≃ᵢ K)) ∧
      (Nonempty (Y ≃ᵢ K) ∨ 0.00000290664785 < a.eigenvalue - d.eigenvalue) := by
  obtain ⟨j⟩ := k.isometry
  letI : CompactSpace K := j.symm.toHomeomorph.compactSpace
  letI : CompactSpace Y := e.symm.toHomeomorph.compactSpace
  rw [d.equality,a.equality]
  have lower := s.metric.1
  obtain ⟨m,u⟩ := restricted_maximum b.bounds sys e h k (by linarith only [lower])
  refine ⟨m,u,?_⟩
  rcases high_alternative b.bounds sys e h with low | iso
  · right; linarith only [lower,low]
  · exact .inl (iso.map fun i => i.trans j.symm)

theorem necessary (d : Calculus Y) [CompactSpace Y] (b : Sakurai Y ℓ)
    (high : 2.677930 ≤ d.eigenvalue) : 3.92932 < ℓ :=
  metric_systole b.bounds (high.trans_eq d.equality)

#print axioms necessary
#print axioms rigid
end
end Klein.Hexagonal.Poisson
