import UAction
import UQuatLaws

/-! The disk action of a norm-one integral quaternion respects multiplication.
Reflection in the imaginary axis induces the involution flip. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

namespace Hurwitz
variable (q p : Hurwitz)

theorem act_mul (hp : p.nrd eta = 1) {z : ℂ} (hz : ‖z‖<1) :
    (q.mul p).act z = q.act (p.act z) := by
  have h := p.inside_den hp hz
  have a : p.lowerRow z * q.upper (p.act z) = (q.mul p).upper z := by
    rw [upper,upper,act,mul_alpha,mul_beta,mul_add,mul_left_comm,mul_div_cancel₀ _ h]
    unfold upper lowerRow
    ring
  have b : p.lowerRow z * q.lowerRow (p.act z) = (q.mul p).lowerRow z := by
    rw [lowerRow.eq_def q,lowerRow.eq_def (q.mul p),act,mul_alpha,mul_beta,mul_add,mul_left_comm,
      mul_div_cancel₀ _ h]
    simp only [upper,lowerRow,map_add,map_mul,starRingEnd_self_apply]
    ring
  rw [act,←a,←b,mul_div_mul_left _ _ h]
  rfl

theorem act_adj (h : q.nrd eta = 1) {z : ℂ} (hz : ‖z‖<1) :
    q.adj.act (q.act z) = z := by
  have a : (q.adj.mul q).alpha eta = 1 := by
    rw [mul_alpha,adj_alpha,adj_beta]
    linear_combination q.unit_matrix h
  have b : (q.adj.mul q).beta eta = 0 := by
    rw [mul_beta,adj_alpha,adj_beta]
    ring
  rw [←act_mul _ _ h hz]
  simp [act,upper,lowerRow,a,b]

theorem act_flip (z : ℂ) : q.flip.act (-conj z) = -conj (q.act z) := by
  simp only [act,upper,lowerRow,flip_alpha,flip_beta,map_div₀,map_add,map_mul,map_neg,
    starRingEnd_self_apply,neg_mul_neg,mul_neg,neg_mul,neg_neg]
  rw [←neg_add,neg_div]

theorem act_neg (z : ℂ) : q.neg.act z = q.act z := by
  simp only [act,upper,lowerRow,neg_alpha,neg_beta,map_neg,neg_mul,←neg_add,neg_div_neg_eq]

#print axioms act_mul
#print axioms act_adj
#print axioms act_flip
end Hurwitz
end
end Klein.Stability.Tiles.Triangulation
