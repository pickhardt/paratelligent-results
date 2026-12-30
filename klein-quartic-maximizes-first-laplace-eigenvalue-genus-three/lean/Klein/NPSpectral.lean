import JBSpectral

/-! Orthogonal projection onto a *multiple* eigenvalue.
The closest point is unique without a choice of basis. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

namespace Tiles.Expansion
variable {c : Calculus H} (b : Expansion c g)
theorem fixed {z : H} (hz : c.global z) (e : c.lap z = g • c.u z) :
    b.operators.P (c.u z) = z := by
  apply b.faithful
  apply b.ext
  intro i
  change b.coeff (c.u (b.op b.main (c.u z))) i = _
  rw [b.action]
  have q := b.diagonal z hz i
  rw [e,map_smul,Pi.smul_apply,smul_eq_mul] at q
  simp only [main,pick]
  split
  · exact one_mul _
  · rename_i h
    have v : b.coeff (c.u z) i = 0 :=
      (mul_eq_zero.mp (show (b.eigen i-g)*b.coeff (c.u z) i = 0 by
        rw [sub_mul,← q,sub_self])).resolve_left (sub_ne_zero.mpr h)
    rw [v,mul_zero]

theorem unique (f z : H) (hz : c.global z) (e : c.lap z = g • c.u z)
    (same : ‖c.u (f-z)‖^2 = ‖c.u (f-b.operators.Y f)‖^2) :
    z = b.operators.Y f := by
  let y := b.operators.Y f
  have p : b.operators.P (c.u (f-y)) = 0 := by
    unfold y Operators.Y
    rw [map_sub,map_sub,b.operators.idem,sub_self]
  have a : b.operators.P (c.u (y-z)) = y-z := by
    rw [map_sub,map_sub,b.fixed hz e]
    exact congrArg (· - z) (b.operators.idem _)
  have perp : ⟪c.u (y-z),c.u (f-y)⟫ = 0 := by
    calc
      _ = ⟪c.u (b.operators.P (c.u (y-z))),c.u (f-y)⟫ := by rw [a]
      _ = 0 := by rw [b.operators.selfAdj,p,map_zero,inner_zero_right]
  have t : ‖c.u (y-z)‖^2 = 0 := by
    have r := norm_add_sq_real (c.u (y-z)) (c.u (f-y))
    rw [← map_add,show y-z+(f-y)=f-z by abel,perp,same] at r
    change ‖c.u (f-y)‖^2 = _ at r
    linarith only [r]
  have eq : c.u (y-z) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp t)
  exact (sub_eq_zero.mp (b.faithful (eq.trans (map_zero c.u).symm))).symm

#print axioms unique
end Tiles.Expansion
end
end Klein.Stability
