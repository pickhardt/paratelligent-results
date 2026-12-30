import FifteenNorm
import FourteenBracketLocal
import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Independence of frame and comparison with the quintic chart

The two rows of a matrix specify the new one-forms. Every odd bracket
transforms by the determinant, even if the matrix is singular. For a
unitary matrix this preserves both the bracket norm and the density.
On a regular branch one can use the covariant jets of 1/y and z/y in
the very same bracket. -/

namespace Bolza.Crossing
open Matrix MeasureTheory
noncomputable section

variable {Ω : Type*}

/-- Simultaneous linear change of the two sections at every jet order. -/
def reframe (A : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin 2 → ℕ → Ω → ℂ)
    (α : Fin 2) (r : ℕ) (x : Ω) : ℂ := (A *ᵥ fun β => u β r x) α

theorem B_reframe (j : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u : Fin 2 → ℕ → Ω → ℂ) (α β : Fin 2) (x : Ω) :
    B j (reframe A u) α β x =
      A α 0 * A β 0 * B j u 0 0 x + A α 0 * A β 1 * B j u 0 1 x +
      A α 1 * A β 0 * B j u 1 0 x + A α 1 * A β 1 * B j u 1 1 x := by
  simp only [B, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro r _
  simp only [reframe, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem B_det (j : ℕ) (hj : Odd j) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (u : Fin 2 → ℕ → Ω → ℂ) (x : Ω) :
    B j (reframe A u) 0 1 x = A.det * B j u 0 1 x := by
  rw [B_reframe, B_diag j hj, B_diag j hj, B_swap j u 0 1, hj.neg_one_pow, det_fin_two]
  ring

private theorem det_norm_sq {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) : ‖A.det‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.sq_norm, ← Complex.mul_conj, Complex.ofReal_one]
  exact (unitary.mem_iff.mp (Matrix.det_of_mem_unitary hA)).2

theorem B_unitary_sq (j : ℕ) (hj : Odd j) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (u : Fin 2 → ℕ → Ω → ℂ) (x : Ω) :
    ‖B j (reframe A u) 0 1 x‖ ^ 2 = ‖B j u 0 1 x‖ ^ 2 := by
  rw [B_det j hj, norm_mul, mul_pow, det_norm_sq hA, one_mul]

private theorem energy_two (v : Fin 2 → ℂ) :
    ((‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def,
    Complex.ofReal_add, Complex.sq_norm, ← Complex.mul_conj]
  ring

theorem energy_unitary {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    ‖(A *ᵥ v) 0‖ ^ 2 + ‖(A *ᵥ v) 1‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
  have h : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  apply Complex.ofReal_injective
  rw [energy_two, energy_two, star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, vecMul_one]

namespace JetPair
variable [MeasurableSpace Ω] {ν : Measure Ω} (P : JetPair ν)

/-- Separate unit norms suffice for the mean. Orthogonality is unnecessary here. -/
theorem mean_of_normalized
    (hn : ∀ α, (∫ x, ‖P.u α 0 x‖ ^ 2 ∂ν) = 1) : (∫ x, P.U x ∂ν) = 2 := by
  have hi (α) : Integrable (fun x => ‖P.u α 0 x‖ ^ 2) ν :=
    Integrable.of_integral_ne_zero (by rw [hn]; norm_num)
  unfold U
  rw [integral_add (hi 0) (hi 1), hn, hn]
  norm_num

theorem variance_of_normalized [IsProbabilityMeasure ν]
    (hn : ∀ α, (∫ x, ‖P.u α 0 x‖ ^ 2 ∂ν) = 1) :
    6 * P.H 0 - 4 = ∫ x, (P.U x - 2) ^ 2 ∂ν := P.variance (P.mean_of_normalized hn)

variable (Q : JetPair ν) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hu : Q.u = reframe A P.u)
    (hw : Q.w = P.w)

include hA hu in
theorem U_unitary : Q.U = P.U := by
  funext x
  unfold U
  rw [hu]
  exact energy_unitary hA (fun β => P.u β 0 x)

include hA hu hw in
theorem mass_unitary (j : ℕ) (hj : Odd j) : Q.mass j 0 1 = P.mass j 0 1 := by
  simp only [mass, hu, hw, B_unitary_sq j hj hA]

include hA hu hw in
theorem third_unitary : Q.third = P.third := by
  rw [third, third, P.mass_unitary Q hA hu hw 3 (by decide)]

include hA hu hw in
theorem fifth_unitary : Q.fifth = P.fifth := by
  rw [fifth, fifth, P.mass_unitary Q hA hu hw 5 (by decide)]

end JetPair

/-- The canonical pair in a local quintic coordinate. -/
def quinticJets (Γ y : ℂ → ℂ) (α : Fin 2) : ℕ → ℂ → ℂ :=
  if α = 0 then Bracket.D Γ (fun z => 1 / y z) else Bracket.D Γ (fun z => z / y z)

theorem B_quintic (Γ y : ℂ → ℂ) (j : ℕ) (x : ℂ) :
    B j (quinticJets Γ y) 0 1 x = Bracket.localBracket Γ y j x := by
  simp [B, quinticJets, Bracket.localBracket]

/-- The two expressions from the quintic chart after any constant basis change. -/
theorem B_quintic_forms (p : Quintic) (Γ y : ℂ → ℂ) {x : ℂ}
    (hΓ : AnalyticAt ℂ Γ x) (hy : Bracket.Branch p y x)
    (hS : Bracket.Schwarzian p Γ x) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    p.eval x ^ 2 * B 3 (reframe A (quinticJets Γ y)) 0 1 x =
      A.det * ((-40) * (p.σ * x ^ 2 + p.τ * x + p.υ)) ∧
    p.eval x ^ 3 * B 5 (reframe A (quinticJets Γ y)) 0 1 x =
      A.det * (p.n4*x^4 + p.n3*x^3 + p.n2*x^2 + p.n1*x + p.n0) := by
  constructor
  · rw [B_det 3 (by decide), B_quintic, mul_left_comm, Bracket.local_third p Γ y hΓ hy hS]
  · rw [B_det 5 (by decide), B_quintic, mul_left_comm, Bracket.local_fifth p Γ y hΓ hy hS]

#print axioms B_det
#print axioms JetPair.variance_of_normalized
#print axioms JetPair.U_unitary
#print axioms JetPair.third_unitary
#print axioms JetPair.fifth_unitary
#print axioms B_quintic_forms
end
end Bolza.Crossing
