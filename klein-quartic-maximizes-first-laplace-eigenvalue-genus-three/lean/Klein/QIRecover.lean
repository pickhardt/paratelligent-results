import QCenter
import QINormal

/-! A projective action on all disk centers covers every point of the
quartic. Its linear representative therefore takes the quartic into itself
and has all three coordinate vectors in its image. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
namespace Disks
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} {ν : Measure B}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : ℝ}
  {d : Trivialization μ}

private theorem twice (e : Bool) (z : Triple) : orientTriple e (orientTriple e z) = z := by
  funext i
  cases e <;> simp [orientTriple,direct_value]

variable (b : Disks d) (a : Triangulation H μ ν g) (k : Symmetry.G) (A : M)
  (law : ∀ x, SamePoint (b.p (a.move slides k x))
    (paint A (orientTriple (item k).sign (b.p x))))

omit [IsFiniteMeasure μ] in
theorem oriented_onto (e : Bool) {z : Triple} (hn : z ≠ 0) (hz : klein z = 0) :
    ∃ x : S, SamePoint (orientTriple e (b.p x)) z := by
  have ne : orientTriple e z ≠ 0 := by
    intro he
    apply hn
    rw [← twice e z,he]
    funext i
    simp [orientTriple]
  have hc : klein (orientTriple e z) = 0 := by
    cases e
    · rw [conjugate_triple]
      simpa [klein,conjugate] using congrArg conj hz
    · exact hz
  obtain ⟨x,c,hc',he⟩ := b.onto _ ne hc
  change b.p x = c • orientTriple e z at he
  refine ⟨x,direct e c,by simpa using hc',?_⟩
  rw [he]
  funext i
  change direct e (c * orientTriple e z i) = direct e c * z i
  rw [direct_mul]
  exact congrArg ((direct e c) * ·) (congrFun (twice e z) i)

include law in
theorem recover_preserve (z : Triple) (hz : klein z = 0) : klein (paint A z) = 0 := by
  by_cases h : z = 0
  · subst z
    simp [paint,klein]
  obtain ⟨x,c,hc,he⟩ := b.oriented_onto (item k).sign h hz
  obtain ⟨r,hr,hx⟩ := law x
  have v := (b.frame (a.move slides k x)).curve
  rw [hx,he,paint_smul,smul_smul,klein_smul] at v
  exact (mul_eq_zero.mp v).resolve_left (pow_ne_zero 4 (mul_ne_zero hr hc))

include law in
theorem recover_image {z : Triple} (hn : z ≠ 0) (hz : klein z = 0) :
    ∃ q, paint A q = z := by
  obtain ⟨y,c,hc,he⟩ := b.onto z hn hz
  change b.p y = c • z at he
  obtain ⟨x,hx⟩ := (a.move slides k).surjective y
  obtain ⟨r,_,hr⟩ := law x
  rw [hx,he] at hr
  refine ⟨c⁻¹ • r • orientTriple (item k).sign (b.p x), ?_⟩
  rw [paint_smul,paint_smul,← hr,inv_smul_smul₀ hc]

include law in
theorem recover_det : det A ≠ 0 := by
  obtain ⟨u,hu⟩ := b.recover_image a k A law (z:=![1,0,0])
    (fun h => one_ne_zero (congrFun h 0)) (by simp [klein])
  obtain ⟨v,hv⟩ := b.recover_image a k A law (z:=![0,1,0])
    (fun h => one_ne_zero (congrFun h 1)) (by simp [klein])
  obtain ⟨w,hw⟩ := b.recover_image a k A law (z:=![0,0,1])
    (fun h => one_ne_zero (congrFun h 2)) (by simp [klein])
  intro he
  have e := paint_wedge A u v w
  rw [hu,hv,hw,he,zero_mul] at e
  simp [wedge,det] at e

def recover : Automorphism where
  A := A
  nonsingular := b.recover_det a k A law
  preserve := b.recover_preserve a k A law

#print axioms recover
end Disks
end
end Klein.Stability.Tiles.Triangulation
