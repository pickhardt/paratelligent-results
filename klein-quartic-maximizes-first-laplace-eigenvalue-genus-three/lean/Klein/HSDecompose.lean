import HSCoordinates
import HSIntegral

/-! # Recovering the real coordinates of each integral operator

The scalar is one third of the trace. The eight other entries are
the coordinates against the orthonormal system in HSCoordinates.
-/
namespace Klein.KMP
open Moments
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

def scalar (A : T) := ((entry A 0 0).re + (entry A 1 1).re + (entry A 2 2).re)/3

def vector (A : T) : V := (EuclideanSpace.equiv (Fin 8) ℝ).symm
  ![t*((entry A 0 0).re-(entry A 1 1).re),
    s*((entry A 0 0).re+(entry A 1 1).re-2*(entry A 2 2).re),
    2*t*(entry A 0 1).re, 2*t*(entry A 0 1).im,
    2*t*(entry A 0 2).re, 2*t*(entry A 0 2).im,
    2*t*(entry A 1 2).re, 2*t*(entry A 1 2).im]

theorem split_entry {A : T} (h : A.IsSymmetric) (i j : Fin 3) :
    entry A i j = (if i = j then (scalar A : ℂ) else 0) + mat (vector A) i j := by
  have symm (k l : Fin 3) : entry A k l = conj (entry A l k) := by
    rw [entry,entry,inner_conj_symm,h]
  have real (k : Fin 3) : (entry A k k).im = 0 := Complex.conj_eq_iff_im.mp (symm k k).symm
  fin_cases i <;> fin_cases j <;>
    simp [mat,scalar,vector,off,symm 1 0,symm 2 0,symm 2 1] <;>
    apply Complex.ext <;>
    simp [real] <;>
    ring_nf <;>
    simp only [t_sq,s_sq] <;> ring

theorem decompose {A : T} (h : A.IsSymmetric) :
    A = (scalar A : ℂ) • (LinearMap.id : T) + X (vector A) := by
  apply entries_ext
  intro i j
  rw [split_entry h]
  change _ = ⟪std i, ((scalar A : ℂ) • std j + X (vector A) (std j))⟫_ℂ
  rw [inner_add_right,inner_smul_right]
  have m : ⟪std i,X (vector A) (std j)⟫_ℂ = mat (vector A) i j := matrix_entry _ i j
  rw [m]
  split
  · subst j
    rw [inner_self_eq_norm_sq_to_K,std.orthonormal.1 i]
    simp
  · rw [std.inner_eq_zero ‹i ≠ j›,mul_zero]

namespace Fields
variable (d : Fields)
def q (n : ℕ) := scalar (d.operator n)
def E (n : ℕ) := vector (d.operator n)

theorem diag (b : Basis3) (n : ℕ) (i : Fin 3) :
    d.c b n i i = ↑(system.density b d.q d.E i n) := by
  have real : (↑(⟪b i,X (d.E n) (b i)⟫_ℂ).re : ℂ) = ⟪b i,X (d.E n) (b i)⟫_ℂ :=
    Complex.conj_eq_iff_re.mp (system.conj_entry b _ i i)
  rw [d.entry,decompose (d.hermitian n)]
  change ⟪b i,((d.q n:ℂ) • b i + X (d.E n) (b i))⟫_ℂ =
    ↑(d.q n + (⟪b i,X (d.E n) (b i)⟫_ℂ).re)
  rw [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.1 i,
    Complex.ofReal_add,real]
  simp

theorem transposed (b : Basis3) (n : ℕ) (i j : Fin 3) (hne : i ≠ j) :
    d.c b n i j * d.c b n j i = (↑(system.mag b (d.E n) i j ^ 2) : ℂ) := by
  rw [d.entry,d.entry,decompose (d.hermitian n)]
  change ⟪b j,((d.q n:ℂ) • b i + X (d.E n) (b i))⟫_ℂ *
    ⟪b i,((d.q n:ℂ) • b j + X (d.E n) (b j))⟫_ℂ = _
  rw [inner_add_right,inner_add_right,inner_smul_right,inner_smul_right,
    b.inner_eq_zero hne,b.inner_eq_zero hne.symm,mul_zero,zero_add,zero_add,
    mul_comm]
  have e : ⟪b j,X (d.E n) (b i)⟫_ℂ = conj ⟪b i,X (d.E n) (b j)⟫_ℂ :=
    (system.conj_entry b _ _ _).symm
  rw [e,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rfl
end Fields
#print axioms decompose
end
end Klein.KMP
