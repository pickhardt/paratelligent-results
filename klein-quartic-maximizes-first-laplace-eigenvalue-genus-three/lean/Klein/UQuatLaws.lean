import UQuat

/-! The split embedding and the reflection on the quaternion order.
The norm relation for the split coordinates makes each norm-one
element act by a disk isometry. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 28000

variable (q p : Hurwitz)


theorem eta_split : 3 ≤ t eta ^ 2 := by
  obtain ⟨_,_,be,bu,bv,_⟩ := bounds eta_spec.1 eta_spec.2
  exact (places be bu bv).1

theorem mul_alpha : (q.mul p).alpha eta =
    q.alpha eta * p.alpha eta + q.beta eta * conj (p.beta eta) := by
  have h := Real.sq_sqrt (sub_nonneg.mpr eta_split)
  apply Complex.ext <;>
    simp only [alpha,beta,mul,trace,axis,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  · linear_combination -(q.c eta * p.c eta + q.d eta * p.d eta) / 4 * h
  · linear_combination -(q.d eta * p.c eta - q.c eta * p.d eta) / 4 * h

theorem mul_beta : (q.mul p).beta eta =
    q.alpha eta * p.beta eta + q.beta eta * conj (p.alpha eta) := by
  apply Complex.ext <;>
    simp only [alpha,beta,mul,trace,axis,Complex.add_re,Complex.add_im,Complex.mul_re,
      Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im] <;> ring

private theorem norm_mul_formula (a b c d : ℂ) :
    ‖a*c + b*conj d‖^2 - ‖a*d + b*conj c‖^2 =
    (‖a‖^2 - ‖b‖^2)*(‖c‖^2 - ‖d‖^2) := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,←Motion.mulbar,map_add,map_mul,
    starRingEnd_self_apply]
  ring

theorem mul_nrd : (q.mul p).nrd eta = q.nrd eta * p.nrd eta := by
  rw [← (q.mul p).matrix_norm eta_split,← q.matrix_norm eta_split,
    ← p.matrix_norm eta_split,mul_alpha,mul_beta,norm_mul_formula]

theorem adj_alpha : q.adj.alpha eta = conj (q.alpha eta) := by
  apply Complex.ext <;> simp [alpha,adj,axis,trace] <;> ring

theorem adj_beta : q.adj.beta eta = -q.beta eta := by
  apply Complex.ext <;> simp [beta,adj]

theorem adj_nrd : q.adj.nrd eta = q.nrd eta := by
  rw [← q.adj.matrix_norm eta_split,← q.matrix_norm eta_split,adj_alpha,adj_beta]
  simp only [Complex.norm_conj,norm_neg]

theorem flip_alpha : q.flip.alpha eta = conj (q.alpha eta) := by
  apply Complex.ext <;> simp [alpha,flip,axis,trace] <;> ring

theorem flip_beta : q.flip.beta eta = -conj (q.beta eta) := by
  apply Complex.ext <;> simp only [beta,flip,Complex.neg_re,Complex.neg_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im] <;> ring

theorem flip_nrd : q.flip.nrd eta = q.nrd eta := by
  rw [← q.flip.matrix_norm eta_split,← q.matrix_norm eta_split,flip_alpha,flip_beta]
  simp only [Complex.norm_conj,norm_neg]

theorem neg_alpha : q.neg.alpha eta = -q.alpha eta := by
  apply Complex.ext <;> simp [alpha,neg,axis,trace] <;> ring

theorem neg_beta : q.neg.beta eta = -q.beta eta := by
  apply Complex.ext <;> simp [beta,neg]

theorem neg_nrd : q.neg.nrd eta = q.nrd eta := by
  rw [← q.neg.matrix_norm eta_split,← q.matrix_norm eta_split,neg_alpha,neg_beta]
  simp only [Complex.norm_conj,norm_neg]

#print axioms mul_nrd
#print axioms adj_nrd
#print axioms flip_nrd
#print axioms neg_nrd
end
end Klein.Stability.Tiles.Triangulation.Hurwitz

