import WSpectral
import WDomain

/-! # Scalar eigenfunctions and the sixteen real components

The domain condition on coefficient arrays separates by component.
Solve each scalar equation independently and assemble the solutions. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 36000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ScalarBasis
variable {d : Domain H μ ν} {g : ℝ} (b : ScalarBasis d g)

def array : ColumnSpace H →ₗ[ℝ] (ℕ → Fin 16 → ℝ) where
  toFun x n i := b.coeff (x i) n
  map_add' x y := by ext n i; simp
  map_smul' c x := by ext n i; simp

private theorem component (a : ℕ → Fin 16 → ℝ)
    (h : Summable (fun n => ∑ i, (a n i)^2)) (i : Fin 16) :
    Summable (fun n => (a n i)^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => Finset.single_le_sum (f:=fun j => (a n j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) h

variable [CompleteSpace H]

theorem array_norm (x : ColumnSpace H) :
    HasSum (fun n => ∑ j, (b.array x n j)^2) (‖x‖^2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact hasSum_sum (f:=fun j n => (b.coeff (x j) n)^2) (fun j _ => b.parseval (x j))

theorem solve_columns (mr : Measurable d.pole.r) (a : ℕ → Fin 16 → ℝ)
    (ha : Summable (fun n => ∑ i, (a n i)^2))
    (hl : Summable (fun n => ∑ i, (b.scalar.eigen n * a n i)^2)) :
    ∃ x, (columns d mr).calculus.global x ∧
      ∀ n j, b.array ((columns d mr).u x) n j = a n j := by
  have j (i : Fin 16) := b.domain (fun n => a n i) (component a ha i)
    (component (fun n j => b.scalar.eigen n * a n j) hl i)
  choose f m c using j
  exact ⟨(WithLp.equiv 2 _).symm f,(global_iff d mr _).mpr m,fun n i => c i n⟩

def vector (mr : Measurable d.pole.r) : VectorBasis (columns d mr).calculus g where
  scalar := b.scalar
  coeff := b.array
  parseval := b.array_norm
  faithful := by
    intro x y h
    ext i
    exact b.faithful (congrArg (fun q : ColumnSpace H => q i) h)
  domain := b.solve_columns mr
  diagonal x hx n i := b.diagonal ((global_iff d mr x).mp hx i) n

#print axioms array_norm
#print axioms solve_columns
#print axioms vector
end ScalarBasis
end
end Klein.Stability.Tiles.Triangulation.Standard

