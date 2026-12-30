import QCSmooth

/-! The projective residue formula for the three canonical sections.
For a lift p and its derivative v, the linear functional det(p,v,-)
equals λ dF_p. Multiplying by p removes the choice of lift. -/
namespace Klein.Stability.Symmetry.Canonical
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 26000

def dK (p v : Triple) := ∑ i, kleinGrad p i * v i

def wedge (p v w : Triple) := det ![p,v,w]

def regular (p v : Triple) : Prop := ∃ w : Triple, wedge p v w ≠ 0

structure Tangent (p v : Triple) : Prop where
  ne : p ≠ 0
  curve : klein p = 0
  tangent : dK p v = 0
  immersion : regular p v

private theorem transversal {p : Triple} (hp : p ≠ 0) :
    ∃ w : Triple, dK p w = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, kleinGrad p i ≠ 0 := by
    by_contra! h
    exact klein_smooth hp (funext h)
  refine ⟨fun j => if i=j then (kleinGrad p i)⁻¹ else 0, ?_⟩
  simp [dK, mul_ite,hi]

def normal (p : Triple) : Triple :=
  if h : p ≠ 0 then (transversal h).choose else 0

theorem normal_dK {p : Triple} (hp : p ≠ 0) : dK p (normal p) = 1 := by
  rw [normal,dif_pos hp]
  exact (transversal hp).choose_spec

def residue (p v : Triple) := wedge p v (normal p)

def canonical (p v : Triple) := residue p v • p

private theorem alternation (g p v w t : Triple) :
    (∑ i, g i*t i) * wedge p v w = (∑ i, g i*p i) * wedge t v w +
      (∑ i, g i*v i) * wedge p t w + (∑ i, g i*w i) * wedge p v t := by
  simp [Fin.sum_univ_three,wedge,det]
  ring

namespace Tangent
variable {p v : Triple} (h : Tangent p v)
include h

theorem adjunction (w : Triple) : wedge p v w = residue p v * dK p w := by
  have e : dK p (normal p) * wedge p v w = dK p p * wedge (normal p) v w +
      dK p v * wedge p (normal p) w + dK p w * residue p v :=
    alternation _ _ _ _ _
  rw [normal_dK h.ne, one_mul,show dK p p = 0 by rw [dK,klein_euler,h.curve,mul_zero],
    h.tangent,zero_mul,zero_mul,zero_add,zero_add,mul_comm] at e
  exact e

theorem nonzero : residue p v ≠ 0 := by
  obtain ⟨w,hw⟩ := h.immersion
  intro e
  exact hw (by rw [h.adjunction,e,zero_mul])

theorem basepoint : canonical p v ≠ 0 := smul_ne_zero h.nonzero h.ne
theorem canonical_curve : klein (canonical p v) = 0 := by
  rw [canonical,klein_smul,h.curve,mul_zero]

end Tangent
#print axioms Tangent.adjunction
#print axioms Tangent.basepoint
end
end Klein.Stability.Symmetry.Canonical
