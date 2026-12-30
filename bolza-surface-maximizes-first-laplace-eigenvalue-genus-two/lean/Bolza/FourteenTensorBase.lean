import Chart

/-! Gram comparison in arbitrary tensor slots. The direction of the
linear map is from coefficients in the monic basis to coefficients in
an orthonormal basis. The comparison is therefore a lower bound on
the output norm. No inversion of a Gram matrix is needed. -/
namespace Bolza.ChartTensor
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

abbrev Pair (A : Type) := Bool → A
abbrev Change := Pair ℂ →ₗ[ℂ] Pair ℂ

def both {A : Type} (M : A → ℝ) (x : Pair A) := M (x false) + M (x true)
def square (z : ℂ) := ‖z‖^2
def mass := both square
def mass₂ := both mass
def mass₃ := both mass₂
def mass₄ := both mass₃

/-- Apply a map in the outer slot and leave the inner slot untouched. -/
def lift {A : Type} (C : Pair A → Pair A) (x : Pair (Pair A)) (i j : Bool) : A :=
  C (fun k => x k j) i

def adapt₂ (C : Change) (x : Pair (Pair ℂ)) := lift C (fun i => C (x i))
def adapt₃ (C : Change) (x : Pair (Pair (Pair ℂ))) :=
  lift (lift C) (fun i => adapt₂ C (x i))
def adapt₄ (C : Change) (x : Pair (Pair (Pair (Pair ℂ)))) :=
  lift (lift (lift C)) (fun i => adapt₃ C (x i))

variable {A : Type} {M : A → ℝ} {C : Pair A → Pair A} {h : ℝ}

theorem lift_columns (e : ∀ x i, M (x i) ≤ h * both M (C x)) :
    ∀ (x : Pair (Pair A)) i, both M (x i) ≤ h * both (both M) (lift C x) := by
  intro x i
  have a := e (fun k => x k false) i
  have b := e (fun k => x k true) i
  dsimp only [both,lift] at a b ⊢
  linarith only [a,b]

theorem lift_operator (e : ∀ x, both M x ≤ h * both M (C x)) :
    ∀ x, both (both M) x ≤ h * both (both M) (lift C x) := by
  intro x
  have a := e (fun k => x k false)
  have b := e (fun k => x k true)
  dsimp only [both,lift] at a b ⊢
  linarith only [a,b]

theorem sum_bound {x y : Pair A} {s : ℝ}
    (e : ∀ i, M (x i) ≤ s * M (y i)) : both M x ≤ s * both M y := by
  rw [both,both,mul_add]
  exact add_le_add (e false) (e true)

/-- Allow the two arrays to carry different mass functions. -/
theorem sum_compare {B : Type} {N : B → ℝ} {x : Pair A} {y : Pair B} {s : ℝ}
    (e : ∀ i, M (x i) ≤ s * N (y i)) : both M x ≤ s * both N y := by
  rw [both,both,mul_add]
  exact add_le_add (e false) (e true)

theorem step {n : ℕ} (hh : 0 ≤ h) {a b c : ℝ}
    (e : a ≤ h^n * b) (f : b ≤ h * c) : a ≤ h^(n+1) * c := by
  rw [pow_succ,mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left f (pow_nonneg hh _))

#print axioms lift_columns
#print axioms lift_operator
end
end Bolza.ChartTensor
