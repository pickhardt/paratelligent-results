import GLCenter
import Mathlib.Analysis.InnerProductSpace.Basic
/-! # Tile calculus on the Klein reference surface

All L² spaces (volume, tensor fields and edge spaces) can be realized
in a common real Hilbert space by isometries, taking real inner products
on complex columns. The domain is a separate copy in coordinates for
broken H². In particular the volume inclusion is not the identity.
-/
namespace Klein.Stability
open MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 23000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Flux (u d p : H) where
  div : H
  tensor : H
  outward : (1/100:ℝ) * ‖p‖^2 ≤ ⟪u,div⟫ + 2*⟪d,tensor⟫
  sizeDiv : ‖div‖ ≤ 4*‖u‖
  sizeTensor : ‖tensor‖ ≤ 2*‖u‖

theorem Flux.estimate {u d p : H} (f : Flux u d p) :
    ‖p‖^2 ≤ 400*(‖u‖^2 + ‖u‖*‖d‖) := by
  have a := (le_abs_self _).trans ((abs_real_inner_le_norm u f.div).trans
    (mul_le_mul_of_nonneg_left f.sizeDiv (norm_nonneg _)))
  have b := (le_abs_self _).trans ((abs_real_inner_le_norm d f.tensor).trans
    (mul_le_mul_of_nonneg_left f.sizeTensor (norm_nonneg _)))
  linarith only [a,b,f.outward]

/-- The jump and average of the normal derivative use one common
normal on both banks. The Laplace operator is positive. -/
structure Calculus (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  u : H →ₗ[ℝ] H
  d : H →ₗ[ℝ] H
  dd : H →ₗ[ℝ] H
  lap : H →ₗ[ℝ] H
  p : H →ₗ[ℝ] H
  q : H →ₗ[ℝ] H
  jump : H →ₗ[ℝ] H
  normal : H →ₗ[ℝ] H
  avg : H →ₗ[ℝ] H
  avgN : H →ₗ[ℝ] H
  avg_le : ∀ x, ‖avg x‖ ≤ ‖p x‖
  avgN_le : ∀ x, ‖avgN x‖ ≤ ‖q x‖
  flux : ∀ x, Flux (u x) (d x) (p x)
  fluxD : ∀ x, Flux (d x) (dd x) (q x)
  broken : ∀ x, ‖d x‖^2 = ⟪lap x,u x⟫ + ⟪normal x,avg x⟫ + ⟪jump x,avgN x⟫
  green : ∀ x y, jump y = 0 → normal y = 0 →
    ⟪u x,lap y⟫ = ⟪lap x,u y⟫ + ⟪normal x,avg y⟫ - ⟪jump x,avgN y⟫
  bochner : ∀ x, jump x = 0 → normal x = 0 → ‖dd x‖^2 = ‖lap x‖^2 + ‖d x‖^2

namespace Calculus
variable (c : Calculus H)
def global (x : H) := c.jump x = 0 ∧ c.normal x = 0
def tile (x : H) : TileNorms where
  u := ‖c.u x‖
  v := ‖c.d x‖
  w := ‖c.dd x‖
  p := ‖c.p x‖
  q := ‖c.q x‖
  u0 := norm_nonneg _
  v0 := norm_nonneg _
  w0 := norm_nonneg _
  p0 := norm_nonneg _
  q0 := norm_nonneg _
  traceValue := (c.flux x).estimate
  traceGrad := (c.fluxD x).estimate

theorem energy {x : H} (h : c.global x) : ‖c.d x‖^2 = ⟪c.lap x,c.u x⟫ := by
  rw [c.broken,h.1,h.2]
  simp

private theorem bk {A B C X Y Z : H} {j p q : ℝ}
    (b : ‖B‖ ≤ j) (d : ‖C‖ ≤ j) (u : ‖Y‖ ≤ p) (v : ‖Z‖ ≤ q) :
    |⟪A,X⟫ + ⟪B,Y⟫ + ⟪C,Z⟫| ≤ ‖A‖*‖X‖ + j*(p+q) := by
  have a := abs_real_inner_le_norm A X
  have s := (abs_real_inner_le_norm B Y).trans (mul_le_mul b u (norm_nonneg _)
    ((norm_nonneg _).trans b))
  have t := (abs_real_inner_le_norm C Z).trans (mul_le_mul d v (norm_nonneg _)
    ((norm_nonneg _).trans d))
  linarith only [abs_add_le (⟪A,X⟫ + ⟪B,Y⟫) ⟪C,Z⟫,abs_add_le ⟪A,X⟫ ⟪B,Y⟫,a,s,t]

def shifted (x : H) := c.lap x - Column.ell • c.u x

theorem residual (x y : H) {j : ℝ} (a : ‖c.normal x‖ ≤ j) (b : ‖c.jump x‖ ≤ j)
    (hy : c.global y) :
    |⟪c.u x,c.shifted y⟫| ≤ ‖c.shifted x‖*‖c.u y‖ + j*(‖c.p y‖+‖c.q y‖) := by
  have t := bk (A := c.shifted x) (X := c.u y) a (show ‖-c.jump x‖ ≤ j by simpa)
    (c.avg_le y) (c.avgN_le y)
  convert t using 2
  rw [shifted,shifted,inner_sub_right,inner_sub_left,real_inner_smul_right,
    real_inner_smul_left,c.green x y hy.1 hy.2,inner_neg_left]
  ring

theorem brokenUpper (x : H) {j : ℝ} (a : ‖c.normal x‖ ≤ j) (b : ‖c.jump x‖ ≤ j)
    {r : H} (ortho : ⟪c.shifted x,c.u x⟫ = ⟪r,c.u x⟫) :
    ‖c.d x‖^2 ≤ Column.ell * ‖c.u x‖^2 + ‖r‖*‖c.u x‖ + j*(‖c.p x‖+‖c.q x‖) := by
  have t := bk (A := r) (X := c.u x) a b (c.avg_le x) (c.avgN_le x)
  rw [shifted,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at ortho
  linarith only [c.broken x,ortho,(le_abs_self _).trans t]
#print axioms residual
#print axioms brokenUpper
end Calculus
end
end Klein.Stability
