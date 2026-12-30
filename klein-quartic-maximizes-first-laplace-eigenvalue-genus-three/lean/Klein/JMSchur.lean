import JMBase
import JMFilter
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

namespace ComplexColumn
open Symmetry
open Klein.Column (group class8 CMat frob frob_sq)
open Klein.Column.Trial (backward inverseIndex signedPhase signedPhase_norm)


structure Datum where
  relative : Symmetry.G → Equiv.Perm Symmetry.G
  unit : ∀ g, relative g g = 0
  conjugacy : Conjugacy (Projective.table relative unit)
  plus : Six (Projective.table relative unit) true
  minus : Six (Projective.table relative unit) false
  F : Family plus
  M : Family minus

namespace Datum
variable (a : Datum)

def combine : Parts →ₗ[ℝ] CMat :=
  (mix a.F.base).comp (LinearMap.fst ℝ _ _) + (mix a.M.base).comp (LinearMap.snd ℝ _ _)

theorem apply (z : Parts) : a.combine z = mix a.F.base z.1 + mix a.M.base z.2 := rfl

theorem scalar (z : Parts) :
    frob (a.combine z)^2 = dot z.1 z.1 * a.F.factor + dot z.2 z.2 * a.M.factor := by
  have add (X Y Z : CMat) : pair (X+Y) Z = pair X Z + pair Y Z := by
    simp only [pair,Pi.add_apply,add_mul,Complex.add_re,sum_add_distrib]
  rw [← self,a.apply,add,pair_symm (mix a.F.base _) (_+_),add,pair_symm (mix a.M.base _) (_+_),add,
    pair_symm (mix a.M.base _) (mix a.F.base _),Family.mixed a.F a.M,
    a.F.scaled,a.M.scaled]
  ring

theorem traceless (z : Parts) : ComplexColumn.trace (a.combine z) = 0 := by
  have add (X Y : CMat) :
      ComplexColumn.trace (X+Y) = ComplexColumn.trace X + ComplexColumn.trace Y := by
    simp only [ComplexColumn.trace,Pi.add_apply,Complex.add_re,sum_add_distrib]
  rw [a.apply,add,a.F.trace_all,a.M.trace_all,add_zero]

def scale (b : Bool) := if b then √a.F.factor else √a.M.factor

theorem measure (z : Parts) (b : Bool) (h : reverseNeg z = if b then z else -z) :
    frob (a.combine z)^2 = a.scale b ^ 2 * (dot z.1 z.1 + dot z.2 z.2) := by
  rw [a.scalar]
  cases b
  · have u (i : V) : z.1 i = 0 := by
      have p := congrArg (fun w => w.1 i) h
      change z.1 i = -z.1 i at p
      linarith
    simp [scale,dot,u,Real.sq_sqrt a.M.factor_pos,mul_comm]
  · have v (i : V) : z.2 i = 0 := by
      have p := congrArg (fun w => w.2 i) h
      change -z.2 i = z.2 i at p
      linarith
    simp [scale,dot,v,Real.sq_sqrt a.F.factor_pos,mul_comm]

theorem filtered (z : Parts) :
    signedSum transports true (a.combine z) = a.combine (reverseNeg z) := by
  rw [a.apply,signedAdd,filter_basis a.F a.conjugacy,filter_basis a.M a.conjugacy,a.apply]
  change _ = mix a.F.base z.1 + mix a.M.base (-z.2)
  rw [map_neg]
  rfl

theorem split (z : Parts) :
    ∃ x y : ℝ, x^2 + y^2 = dot z.1 z.1 + dot z.2 z.2 ∧
      frob (a.combine z)^2 = (|a.scale true| * x)^2 + (|a.scale false| * y)^2 := by
  have pos (v : Vec V) : 0 ≤ dot v v := sum_nonneg fun _ _ => mul_self_nonneg _
  refine ⟨√(dot z.1 z.1),√(dot z.2 z.2),?_,?_⟩
  · rw [sq_sqrt (pos _),sq_sqrt (pos _)]
  · simp only [a.scalar,mul_pow,sq_abs,scale,if_true,Bool.false_eq_true,if_false,
      sq_sqrt (pos _),sq_sqrt a.F.factor_pos,sq_sqrt a.M.factor_pos]
    ring

#print axioms split
end Datum
end ComplexColumn
end
end Klein.Stability
