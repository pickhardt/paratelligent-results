import JCControl

/-! # Local comparison from one complex column

The argument uses the very same operator for the mirror and for
each small deformation. The diagonalizing basis is chosen here,
after fixing the deformation, by the Hermitian spectral theorem.
No real form of the projected column is needed. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

variable {S B : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] [MeasurableSpace B]
  {μ : Measure S} [IsFiniteMeasure μ] {ν : Measure B} [IsFiniteMeasure ν]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {c : Calculus H} {g t eig : ℝ}

theorem Deformation.fall {p : Physical μ ν c g} {F : Fields p}
    (D : Deformation p F t eig) (lo : 0 < t) (hi : t ≤ 0.065) :
    loss t < g - eig := by
  let u := D.green.tensor p.model.f
  have coords := D.variation
  obtain ⟨b,tr,norm⟩ := u.basis coords
  obtain ⟨zero,x,y,split,shape⟩ := p.calibration.invariants D.tangent
  let e := fun i => diag b u.op (slot i)
  have tr' : ∑ i ∈ range 8, e i = 0 :=
    (sum_eight (diag b u.op)).trans (tr.trans zero)
  rw [D.size] at split
  have fr : ∑ i ∈ range 8, e i ^ 2 =
      (p.center.plus.component.scale*x)^2 + (p.center.minus.component.scale*y)^2 :=
    (sum_eight (fun j => diag b u.op j ^ 2)).trans (norm.trans shape)
  refine drop p.center.plus.component p.center.minus.component p.center.area lo hi
    (D.frame.weight lo.le) (Filter.Eventually.of_forall (D.frame.metric.lower (D.frame.small lo.le hi)))
    (F.a b) (F.d b) (F.r b) (F.s b) (fun i _ => Fields.rows D lo hi b i)
    (Fields.mass_sum D lo hi b) (Fields.grad_sum D lo hi b) (Fields.projected D lo hi b)
    e ?_ tr' ⟨x,y,split,fr⟩
  intro i _
  have r := Fields.rows D lo hi b i
  exact u.diagonal (b (slot i)) r.1.linearInt r.2.linearInt

#print axioms Deformation.fall
end
end Klein.Stability.ComplexTest
