import QRFlex
import QHHolo

/-! Consistency of the local residue expressions with adjunction using
the actual derivatives of the two local lifts. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 28000
open Symmetry.Canonical

namespace Flex
variable (p : Flex)

theorem local_model : ∀ᶠ t in 𝓝 (0:ℂ),
    Tangent (p.P t) (velocity p.P t) ∧ Tangent (p.Q t) (velocity p.Q t) := by
  obtain ⟨U,hu,op,mem⟩ := mem_nhds_iff.mp (p.holo.eventually_analyticAt.and p.curve)
  have f : DifferentiableOn ℂ p.x U := fun z hz =>
    (hu hz).1.differentiableAt.differentiableWithinAt
  have hf (i : Fin 3) : DifferentiableOn ℂ (fun z => p.P z i) U := by
    fin_cases i
    · exact f
    · exact differentiableOn_id
    · exact differentiableOn_const _
  have hg (i : Fin 3) : DifferentiableOn ℂ (fun z => p.Q z i) U := by
    fin_cases i
    · exact differentiableOn_id
    · exact differentiableOn_const _
    · exact f
  have p0 : ∀ t ∈ U, p.P t ≠ 0 := fun t _ e => by
    simpa [P] using congrFun e 2
  have q0 : ∀ t ∈ U, p.Q t ≠ 0 := fun t _ e => by
    simpa [Q] using congrFun e 1
  have c : ∀ t ∈ U, klein (p.P t) = 0 := by
    intro t ht
    simp [P,klein]
    linear_combination (hu ht).2
  have d : ∀ t ∈ U, klein (p.Q t) = 0 := by
    intro t ht
    simp [Q,klein]
    linear_combination (hu ht).2
  have rp : ∀ t ∈ U, regular (p.P t) (velocity p.P t) := by
    intro t _
    exact ⟨![1,0,0],by simp [wedge,det,P,velocity]⟩
  have rq : ∀ t ∈ U, regular (p.Q t) (velocity p.Q t) := by
    intro t _
    exact ⟨![0,0,1],by simp [wedge,det,Q,velocity]⟩
  filter_upwards [op.mem_nhds mem] with t ht
  exact ⟨lift_tangent op hf p0 c rp t ht, lift_tangent op hg q0 d rq t ht⟩

theorem coefficients : ∀ᶠ t in 𝓝 (0:ℂ),
    canonical (p.P t) (velocity p.P t) = p.lam t • p.P t ∧
    canonical (p.Q t) (velocity p.Q t) = p.lam t • p.Q t := by
  filter_upwards [p.local_model,p.invertible] with t h u
  have m := h.1.adjunction ![1,0,0]
  have n := h.2.adjunction ![0,0,1]
  have r : residue (p.P t) (velocity p.P t) = p.lam t := by
    apply (eq_div_iff u.1).mpr
    simpa [P,velocity,wedge,det,dK,kleinGrad,Fin.sum_univ_three,den,add_comm,mul_assoc,mul_comm,
      mul_left_comm] using m.symm
  have s : residue (p.Q t) (velocity p.Q t) = p.lam t := by
    apply (eq_div_iff u.1).mpr
    simpa [Q,velocity,wedge,det,dK,kleinGrad,Fin.sum_univ_three,den,add_comm,mul_assoc,mul_comm,
      mul_left_comm] using n.symm
  simp only [canonical,r,s,and_self]

end Flex
#print axioms Flex.coefficients
end
end Klein.Stability.Tiles.Triangulation
