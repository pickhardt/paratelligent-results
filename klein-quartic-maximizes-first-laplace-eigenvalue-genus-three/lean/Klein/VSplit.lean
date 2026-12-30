import UPlace
import Mathlib.Data.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! At the distinguished real place, the coordinates in the order basis
1, g₂, g₃, g₂g₃ give a four-dimensional real algebra. The following
linear equivalence carries its multiplication to matrix multiplication
and its reduced norm to the determinant. -/
namespace Klein.Stability.Tiles.Triangulation
open Hurwitz (eta t)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

abbrev RealQuaternion := ℝ × ℝ × ℝ × ℝ
abbrev SplitMatrix := Matrix (Fin 2) (Fin 2) ℝ

namespace RealQuaternion

def product (x y : RealQuaternion) : RealQuaternion :=
  let (a,b,c,d) := x
  let (A,B,C,D) := y
  (a*A-b*B-c*C-t eta*c*B-d*B-d*D,
   a*B+b*A+c*B+c*D-t eta*d*B-d*C,
   a*C+c*A-b*D+c*C-t eta*c*D+d*B,
   a*D+d*A+b*C-c*B+d*C-t eta*d*D)

def nrd (x : RealQuaternion) : ℝ :=
  let (a,b,c,d) := x
  a^2+b^2+c^2+d^2+a*c-t eta*a*d+t eta*b*c+b*d

def mat (x : RealQuaternion) : SplitMatrix :=
  let (a,b,c,d) := x
  let A := (2*a+c-t eta*d)/2
  let B := (2*b+t eta*c+d)/2
  let C := Real.sqrt (t eta^2-3)/2*c
  let D := Real.sqrt (t eta^2-3)/2*d
  !![A+C,B-D;-B-D,A-C]

def coords (m : SplitMatrix) : RealQuaternion :=
  let c := (m 0 0 - m 1 1) / Real.sqrt (t eta^2-3)
  let d := -(m 0 1 + m 1 0) / Real.sqrt (t eta^2-3)
  ((m 0 0 + m 1 1 - c + t eta*d)/2,(m 0 1 - m 1 0 - t eta*c - d)/2,c,d)

theorem coords_mat (x : RealQuaternion) : coords (mat x) = x := by
  obtain ⟨a,b,c,d⟩ := x
  have h := Hurwitz.radial_limits.1.ne'
  ext <;> simp [mat,coords] <;> field_simp [h] <;> ring

theorem mat_coords (m : SplitMatrix) : mat (coords m) = m := by
  have h := Hurwitz.radial_limits.1.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,coords] <;> field_simp [h] <;> ring

theorem mat_product (x y : RealQuaternion) : mat (product x y) = mat x * mat y := by
  obtain ⟨a,b,c,d⟩ := x
  obtain ⟨A,B,C,D⟩ := y
  have hs := Real.sq_sqrt (sub_nonneg.mpr Hurwitz.eta_split)
  simp only [product,mat,Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination -(c*C+d*D)/4 * hs
  · linear_combination (c*D-d*C)/4 * hs
  · linear_combination (d*C-c*D)/4 * hs
  · linear_combination -(c*C+d*D)/4 * hs

theorem mat_det (x : RealQuaternion) : (mat x).det = nrd x := by
  obtain ⟨a,b,c,d⟩ := x
  simp only [nrd,mat,Matrix.det_fin_two_of]
  linear_combination -(c^2+d^2)/4 * Real.sq_sqrt (sub_nonneg.mpr Hurwitz.eta_split)

end RealQuaternion

open RealQuaternion (mat coords)

def realSplit : RealQuaternion ≃ₗ[ℝ] SplitMatrix where
  toFun := mat
  invFun := coords
  left_inv := RealQuaternion.coords_mat
  right_inv := RealQuaternion.mat_coords
  map_add' x y := by
    obtain ⟨a,b,c,d⟩ := x
    obtain ⟨A,B,C,D⟩ := y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat] <;> ring
  map_smul' r x := by
    obtain ⟨a,b,c,d⟩ := x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat] <;> ring

theorem realSplit_mul (x y : RealQuaternion) :
    realSplit (RealQuaternion.product x y) = realSplit x * realSplit y :=
  RealQuaternion.mat_product x y

theorem realSplit_det (x : RealQuaternion) :
    (realSplit x).det = RealQuaternion.nrd x := RealQuaternion.mat_det x

theorem realSplit_one : realSplit (1,0,0,0) = 1 := by
  change mat (1,0,0,0) = (1 : SplitMatrix)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [mat,Matrix.one_apply]

def realMatrix (q : Hurwitz) : SplitMatrix := realSplit (q.a eta,q.b eta,q.c eta,q.d eta)

theorem realMatrix_mul (q p : Hurwitz) :
    realMatrix (q.mul p) = realMatrix q * realMatrix p :=
  realSplit_mul (q.a eta,q.b eta,q.c eta,q.d eta) (p.a eta,p.b eta,p.c eta,p.d eta)

theorem realMatrix_det (q : Hurwitz) : (realMatrix q).det = q.nrd eta :=
  realSplit_det (q.a eta,q.b eta,q.c eta,q.d eta)

theorem realMatrix_entries (q : Hurwitz) :
    realMatrix q = !![(q.alpha eta).re+(q.beta eta).re,(q.alpha eta).im-(q.beta eta).im;
                      -(q.alpha eta).im-(q.beta eta).im,(q.alpha eta).re-(q.beta eta).re] := by
  change mat (q.a eta,q.b eta,q.c eta,q.d eta) = _
  simp [mat,Hurwitz.alpha,Hurwitz.beta,Hurwitz.trace,Hurwitz.axis]

#print axioms realSplit
#print axioms realSplit_mul
#print axioms realSplit_one
#print axioms realSplit_det
#print axioms realMatrix_mul
#print axioms realMatrix_det
#print axioms realMatrix_entries
end
end Klein.Stability.Tiles.Triangulation
