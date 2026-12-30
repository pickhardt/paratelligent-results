import MGConnector
import Mathlib.Algebra.Group.Conj

/-! # Moving a peripheral loop through its remaining seams

All peripheral factors in the base-point description of a tour
occur to the right of the entire untwisted word. Conjugation by
the remaining open path moves each one to its own annulus. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

namespace Paving
open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Deck a} {c g q : Mark.L} {x : Point}


theorem across {G : Type} [Group G] (r u v : G) (k : ℤ) :
    r * ((r⁻¹ * u) * v * (r⁻¹ * u)⁻¹) ^ k = (u * v * u⁻¹) ^ k * r := by
  rw [conj_zpow,conj_zpow,mul_inv_rev,inv_inv]
  simp only [← mul_assoc,mul_inv_cancel,one_mul]

namespace Connector.Stems
variable {B : Connector d c rank} (A : B.Stems) (named : Primitive.Named g c q)
  (j : ℕ) (hj : j < 7)
def gate (j p : ℕ) := (A.tours named).loop j p ^ (-flow c j p)

include hj in
theorem slideGate :
    Steps (slots c j) (fun p r =>
      let u := route (B.segment j) (p::r)
      u * A.gate named j p = B.collar j p * u) := by
  intro b p r e
  have h := suffix _ ((Strip.check named).1 ⟨j,hj⟩).1 b p r e
  simp only [gate,Tours.loop,tours,stem,collar,h]
  exact across _ _ _ _

include hj in
theorem expanded (z : Lift) :
    (A.tours named).word j z =
      route (B.segmentAt j (spin j z)) (slots c j) := by
  refine transport _ _ (fun p => B.collar j p ^ spin j z p) _ ?_
  intro b p r e
  let u := route (B.segment j) (p::r)
  have h := suffix _ ((Strip.check named).1 ⟨j,hj⟩).1 b p r e
  simp only [Tours.letter,Tours.loop,tours,stem,collar,h,← zpow_mul]
  rw [show -flow c j p * spin j z p = -(spin j z p * flow c j p) by ring]
  exact across _ _ _ _

#print axioms expanded
end Connector.Stems
end Paving
end
end Klein.Pants.Weave
