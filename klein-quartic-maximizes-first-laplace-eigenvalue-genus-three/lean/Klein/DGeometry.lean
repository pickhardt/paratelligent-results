import DLocal
import DPoincare
import DUniform
import DCompactPath
import DMin
import DSheets

/-! # Geometry of the metric quotient

The uniform radius is chosen after fixing the marking. The path theorem
uses compactness of the quotient and subdivision of actual chain legs.
Neither statement assumes an external surface model. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

open scoped UpperHalfPlane

theorem half_plane_charts (p : Marking) :
    ∃ R > 0, ∀ x : Glued p, ∃ (z : ℍ)
      (e : ↥(Metric.ball x R) ≃ᵢ ↥(Metric.ball z R)),
      ∀ h : x ∈ Metric.ball x R, (e ⟨x,h⟩).val = z := by
  obtain ⟨R,hR,f⟩ := uniform_charts (locally_hyperbolic p)
  refine ⟨R,hR,fun x => ?_⟩
  obtain ⟨o,e,k⟩ := f x
  exact ⟨planeEquiv o,e.trans (planeBall o R),fun h => congrArg planeEquiv (k h)⟩

theorem glued_segments (p : Marking) : Segments (Glued p) :=
  segments_of_split (glued_split p)

/-- Every pair of points is joined by a constant-speed minimizing path. -/
theorem minimizing_path (p : Marking) (x y : Glued p) :
    ∃ γ : ℝ → Glued p, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → dist (γ s) (γ t) = (t-s) * dist x y := by
  obtain ⟨γ,c,f,g,k⟩ := glued_segments p x y
  refine ⟨γ,c,f,g,fun s t hs st ht => le_antisymm ((dist_comm _ _).le.trans (k s t st)) ?_⟩
  have a := k 0 s hs
  have b := k t 1 ht
  rw [f,dist_comm] at a
  rw [g,dist_comm] at b
  linarith only [a,b,dist_triangle x (γ s) y,dist_triangle (γ s) (γ t) y]

#print axioms point_iff_free
#print axioms actualTiling
#print axioms cuffCircle_embedding
#print axioms locally_hyperbolic
#print axioms half_plane_charts
#print axioms minimizing_path

end
end Klein.Hexagonal
