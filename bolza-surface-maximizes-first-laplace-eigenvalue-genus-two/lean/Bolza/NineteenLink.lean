import NineteenDeform
import NineteenQuintic
import NineteenOrtho
import NineteenEigengerm

/-! # Scalar fields on the same uniformized Bolza curve -/
namespace Bolza.Crossing.SurfaceCentral
open Quasi Surface MeasureTheory
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 17000
variable {B : Uniformized Geo.Quintic.base.moduli} (q : SurfaceCentral B)

def values : Fin 3 → First.Sample (Lp ℝ 2 (area B.ν)) 1 Deformation.allowance.f := by
  letI := B.prob
  exact q.surface.scalar B.centered q.iso

theorem regular (i : Fin 3) :
    ∃ φ : B.Y.Curve → ℝ, ((q.values i).field : B.Y.Curve → ℝ) =ᵐ[area B.ν] φ ∧
      C2 B.cover φ ∧ ∀ x, lap B.cover φ x = B.gap * φ x := by
  letI := B.prob
  have e := q.surface.res.represent (q.surface.cluster B.centered).some
    (q.values i).field (q.surface.support B.centered q.iso i)
  rw [q.surface.first] at e
  exact e

theorem unit (i : Fin 3) : ‖(q.values i).field‖ = 1 := by
  letI := B.prob
  exact q.surface.norm_one B.centered q.iso i

def Symmetric : Prop := by
  letI := B.prob
  exact Mirrors.Law q.surface.orbit.mirrors (q.surface.trials.t.function q.surface.res) Mirrors.T

theorem orthonormal (law : q.Symmetric) : Orthonormal ℝ (fun i => (q.values i).field) := by
  letI := B.prob
  exact q.surface.orthonormal B.centered q.iso law

#print axioms regular
#print axioms orthonormal
end
end Bolza.Crossing.SurfaceCentral
