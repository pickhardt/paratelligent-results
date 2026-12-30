import PVReference
import YInputs
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! # Canonical real coordinates for deformations of the quartic -/
namespace Klein.Hexagonal.Poisson
open Stability.Tiles.Triangulation Stability.Tiles.Triangulation.Standard
open Stability.Tiles.Triangulation.Standard.Broken
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 360000
set_option maxRecDepth 45000
variable {Y K : Type} [MetricSpace Y] [MetricSpace K] {u : UpperUniformization}
open Stability Standard.MirrorCut
open Symmetry

abbrev Parameter := EuclideanSpace ℝ (Sum (Fin 6) (Fin 6))

def frame : Parameter ≃ₗ[ℝ] Parts where
  toFun h := (fun i => h (.inl i),fun i => h (.inr i))
  invFun p := (WithLp.equiv 2 _).symm (Sum.elim p.1 p.2)
  left_inv h := by ext i; cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem norm_identity (h : Parameter) :
    ‖h‖^2 = dot (frame h).1 (frame h).1 + dot (frame h).2 (frame h).2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  simp only [Real.norm_eq_abs,sq_abs]
  simp only [pow_two]
  rfl

namespace Reference
variable {a : Calculus K} (s : Reference a)
abbrev scalar := s.modes.scalarInputs s.gauss s.estimate s.weitzenbock
def data (v : WeakJet.Foundation s.scalar) : QuadraticComparison.Data Parameter a.eigenvalue :=
  ⟨s.uniformization,s.scalar,v,frame,norm_identity⟩

#print axioms norm_identity
#print axioms data
end Reference
end
end Klein.Hexagonal.Poisson
