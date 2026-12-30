import PeriodGraph
import Mathlib.Tactic.FinCases

/-! In graph coordinates the holomorphic and antiholomorphic components
must be written in a basis and its conjugate. The explicit cohomology
basis instead orders the antiholomorphic part in reverse, with a unit
phase on each row. Cup isotropy of the transported columns implies
symmetry of the resulting graph. -/
namespace Bolza.PC
noncomputable section
set_option maxHeartbeats 1600000

abbrev Pair := Fin 2 → ℂ
abbrev Block := Fin 2 → Pair
def top (C : ℕ → ℕ → ℂ) : Block := fun i j => C i.val j.val
def bottom (C : ℕ → ℕ → ℂ) (S : ℝ) (u : Pair) : Block :=
  fun i j => u i * C (3-i.val) j.val / (rowScale S (3-i.val) : ℂ)
def matrix (C : ℕ → ℕ → ℂ) (S : ℝ) (u : Pair) : Block :=
  fun i j => u i * graphEntry C S (3-i.val) j.val

/-- The two columns have zero alternating cup pairing. -/
def Isotropic (A B : Block) : Prop :=
  A 0 0 * B 0 1 + A 1 0 * B 1 1 = A 0 1 * B 0 0 + A 1 1 * B 1 0

variable {C : ℕ → ℕ → ℂ} {S : ℝ} {u : Pair}

theorem matrix_eval (hc : Enclosed C) (hs : 1.42812 ≤ S) (u : Pair) (i j : Fin 2) :
    bottom C S u i j =
      top C 0 j * matrix C S u i 0 + top C 1 j * matrix C S u i 1 := by
  have row : 3-i.val ∈ ({2,3} : Finset ℕ) := by fin_cases i <;> decide
  have a := graph_equations hc hs _ row _ j.isLt
  have t : 0 < rowScale S (3-i.val) := by
    unfold rowScale
    split <;> linarith only [hs]
  change u i * C (3-i.val) j.val / (rowScale S (3-i.val) : ℂ) =
    C 0 j.val * (u i * graphEntry C S (3-i.val) 0) +
    C 1 j.val * (u i * graphEntry C S (3-i.val) 1)
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr t.ne'), ← a]
  ring

private theorem symmetric_aux {A B T : Block} (h : Isotropic A B)
    (hn : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0)
    (mul : ∀ i j, B i j = A 0 j * T i 0 + A 1 j * T i 1) :
    ∀ i j, T i j = T j i := by
  have key : T 0 1 = T 1 0 := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp (show (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (T 0 1 - T 1 0) = 0 from ?_)).resolve_left hn
    calc
      _ = (A 0 0 * B 0 1 + A 1 0 * B 1 1) - (A 0 1 * B 0 0 + A 1 1 * B 1 0) := by
        rw [mul,mul,mul,mul]
        ring
      _ = 0 := sub_eq_zero.mpr h
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact key
  · exact key.symm
  · rfl

theorem matrix_symmetric (hc : Enclosed C) (hs : 1.42812 ≤ S)
    (hi : Isotropic (top C) (bottom C S u)) :
    ∀ i j, matrix C S u i j = matrix C S u j i :=
  symmetric_aux hi (det_ne_zero hc) (matrix_eval hc hs u)

theorem matrix_bound (hc : Enclosed C) (hs : 1.42812 ≤ S) (hu : ∀ i, ‖u i‖ = 1) :
    (‖matrix C S u 0 0‖^2 + ‖matrix C S u 1 0‖^2) +
    (‖matrix C S u 0 1‖^2 + ‖matrix C S u 1 1‖^2) ≤ graphTarget := by
  simp only [matrix,norm_mul,hu,one_mul]
  change (‖graphEntry C S 3 0‖^2 + ‖graphEntry C S 2 0‖^2) +
    (‖graphEntry C S 3 1‖^2 + ‖graphEntry C S 2 1‖^2) ≤ graphTarget
  linarith only [graph_target hc hs]

/-- Any desired holomorphic component is a combination of the top two rows. -/
theorem top_surjective (hc : Enclosed C) (x : Pair) :
    ∃ a b : ℂ, ∀ i, a * top C i 0 + b * top C i 1 = x i := by
  refine ⟨(x 0 * C 1 1 - x 1 * C 0 1) / topDet C,
    (x 1 * C 0 0 - x 0 * C 1 0) / topDet C, ?_⟩
  intro i
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div, ← add_div, div_eq_iff (det_ne_zero hc)]
  fin_cases i
  · change (x 0 * C 1 1 - x 1 * C 0 1) * C 0 0 +
      (x 1 * C 0 0 - x 0 * C 1 0) * C 0 1 = x 0 * topDet C
    unfold topDet
    ring
  · change (x 0 * C 1 1 - x 1 * C 0 1) * C 1 0 +
      (x 1 * C 0 0 - x 0 * C 1 0) * C 1 1 = x 1 * topDet C
    unfold topDet
    ring

#print axioms matrix_bound
#print axioms matrix_symmetric
#print axioms top_surjective
end
end Bolza.PC
