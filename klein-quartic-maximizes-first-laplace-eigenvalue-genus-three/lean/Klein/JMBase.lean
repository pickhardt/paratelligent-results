import HJClass
import HBResponse
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

open Symmetry
abbrev Parts := Vec V × Vec V

def reverseNeg : Parts →ₗ[ℝ] Parts where
  toFun z := (z.1,-z.2)
  map_add' := by intros; simp [neg_add,add_comm]
  map_smul' := by intros; simp

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The real form and i times the real form are independent orthonormal blocks. -/
structure TangentFrame (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  put : Parts →ₗ[ℝ] H
  get : H →ₗ[ℝ] Parts
  read : ∀ x, get (put x) = x
  metric : ∀ x y, ⟪put x,put y⟫ = dot x.1 y.1 + dot x.2 y.2

namespace TangentFrame
variable (r : TangentFrame H)

def J := r.put.comp (reverseNeg.comp r.get)

theorem flip (v : Parts) : r.J (r.put v) = r.put (v.1,-v.2) := by
  rw [J,LinearMap.comp_apply,LinearMap.comp_apply,r.read]
  rfl

theorem preserve (x : H) (h : x ∈ LinearMap.range r.put) :
    r.J x ∈ LinearMap.range r.put := by
  obtain ⟨z,rfl⟩ := h
  exact ⟨_,(r.flip _).symm⟩

theorem twice (x : H) (h : x ∈ LinearMap.range r.put) : r.J (r.J x) = x := by
  obtain ⟨z,rfl⟩ := h
  rw [r.flip,r.flip]
  simp

theorem iso (x : H) (h : x ∈ LinearMap.range r.put) (y : H) (k : y ∈ LinearMap.range r.put) :
    ⟪r.J x,r.J y⟫ = ⟪x,y⟫ := by
  obtain ⟨u,rfl⟩ := h
  obtain ⟨v,rfl⟩ := k
  rw [r.flip,r.flip,r.metric,r.metric]
  simp [dot]

theorem norm (x : Parts) : ‖r.put x‖^2 = dot x.1 x.1 + dot x.2 x.2 := by
  rw [← real_inner_self_eq_norm_sq,r.metric]

end TangentFrame
end
end Klein.Stability
