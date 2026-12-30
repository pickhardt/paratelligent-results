import NAFrame
import HBCollar
/-! Riesz representation in the two orthogonal real blocks. -/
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

namespace Averages
open Symmetry
def dir (i : V) : Vec V := fun j => if j=i then 1 else 0
def coords (q : Parts →ₗ[ℝ] ℝ) : Parts :=
  (fun i => q (dir i,0)/2,fun i => q (0,dir i)/2)

theorem duality (q : Parts →ₗ[ℝ] ℝ) (x : Parts) :
    2*(dot (coords q).1 x.1 + dot (coords q).2 x.2) = q x := by
  have expand : (∑ i : V, x.1 i • (dir i, (0 : Vec V))) +
      (∑ i : V, x.2 i • ((0 : Vec V),dir i)) = x := by
    apply Prod.ext <;> funext i <;> simp [Prod.fst_sum,Prod.snd_sum,sum_apply,dir]
  conv_rhs => rw [← expand,map_add,map_sum,map_sum]
  rw [mul_add]
  unfold dot
  rw [mul_sum,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;>
    simp only [coords,map_smul,smul_eq_mul] <;> ring

variable {n : ℕ} (L : Fin n → ℝ) (m : Parts →ₗ[ℝ] (Fin n → ℝ))
def total : Parts →ₗ[ℝ] ℝ where
  toFun x := ∑ i, L i*m x i
  map_add' := by intros;simp [mul_add,sum_add_distrib]
  map_smul' := by intros;simp [mul_sum,mul_left_comm]
def weighted : Parts →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := √(L i)*m x i
  map_add' := by intros;funext i;simp [mul_add]
  map_smul' := by intros;funext i;simp [mul_left_comm]

variable {c : Calculus H} (b : Tiles.Expansion c g)
def mode := (b.block 0).comp ((weighted L m).comp b.readPair)
def constant := b.block 0 (fun i => √(L i))

theorem adjoint (pos : ∀ k, 0 < L k) (y : H) :
    2*⟪b.writePair (coords (total L m)),y⟫ = ⟪constant L b, mode L m b y⟫ := by
  rw [b.pair_inner,duality,constant,mode,LinearMap.comp_apply,LinearMap.comp_apply,b.dual]
  change (∑ i, L i * m (b.readPair y) i) = _
  apply sum_congr rfl
  intro i _
  rw [b.component]
  change _ = √(L i)*(√(L i)*_)
  rw [← mul_assoc,← sq,Real.sq_sqrt (pos i).le]

#print axioms adjoint
end Averages
end
end Klein.Stability
