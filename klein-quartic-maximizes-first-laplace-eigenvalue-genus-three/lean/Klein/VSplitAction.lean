import VSplit
import VCayley

/-! The real splitting and the disk action agree under the Cayley
transform. The common homogeneous factor is 1-z. -/
namespace Klein.Stability.Tiles.Triangulation
open Hurwitz (eta)
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

def realFrac (m : SplitMatrix) (w : ℂ) : ℂ :=
  ((m 0 0 : ℂ)*w + m 0 1) / ((m 1 0 : ℂ)*w + m 1 1)

def realAct (q : Hurwitz) : ℂ → ℂ := realFrac (realMatrix q.principal)

theorem cayley_rows (q : Hurwitz) {z : ℂ} (h : ‖z‖ < 1) :
    ((realMatrix q 0 0 : ℂ)*upperPoint z + realMatrix q 0 1)*(1-z) =
      Complex.I * (q.lowerRow z + q.upper z) ∧
    ((realMatrix q 1 0 : ℂ)*upperPoint z + realMatrix q 1 1)*(1-z) =
      q.lowerRow z - q.upper z := by
  rw [realMatrix_entries]
  constructor <;>
    rw [add_mul,mul_assoc,upperPoint,div_mul_cancel₀ _ (upper_den_ne h)] <;>
    apply Complex.ext <;> simp [Hurwitz.lowerRow,Hurwitz.upper] <;> ring

theorem upper_matrix_act (q : Hurwitz) (n : q.nrd eta = 1) {z : ℂ} (h : ‖z‖ < 1) :
    upperPoint (q.act z) = realFrac (realMatrix q) (upperPoint z) := by
  have nz := q.inside_den n h
  obtain ⟨a,b⟩ := cayley_rows q h
  rw [realFrac,←mul_div_mul_right _ _ (upper_den_ne h),a,b,upperPoint,Hurwitz.act,
    ←mul_div_mul_right _ _ nz,mul_assoc,add_mul,sub_mul,one_mul,div_mul_cancel₀ _ nz]

theorem upper_act (q : Hurwitz) (n : q.principal.nrd eta = 1) {z : ℂ} (h : ‖z‖ < 1) :
    upperPoint (q.principal.act z) = realAct q (upperPoint z) :=
  upper_matrix_act q.principal n h

#print axioms cayley_rows
#print axioms upper_matrix_act
#print axioms upper_act
end
end Klein.Stability.Tiles.Triangulation
