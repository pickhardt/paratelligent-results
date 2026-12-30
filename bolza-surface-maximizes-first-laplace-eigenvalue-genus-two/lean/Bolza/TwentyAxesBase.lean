import TwentyMatrices
import TwentyWords

/-! # Linear transport and the size of each matrix entry -/
namespace Bolza.Quasi.Mirrors
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 13000
variable {d : ℕ}

def LinearAction (M : Mat d) : Prop :=
  ∀ i (x y : Fin d → ℝ) (a : ℝ), M i (x + a • y) = M i x + a • M i y

theorem linearT : LinearAction T := by
  intro i x y a
  funext k
  fin_cases i <;> fin_cases k <;> norm_num [T,mThree] <;> ring

theorem linearU : LinearAction U := by
  intro i x y a
  funext k
  fin_cases i <;> fin_cases k <;> norm_num [U,mFour,mLast] <;> ring

theorem linearE : LinearAction E := by
  intro i x y a
  funext k
  fin_cases i <;> fin_cases k <;> norm_num [E] <;> ring

variable {M : Mat d}
theorem LinearAction.word (h : LinearAction M) (w : Word) (x y : Fin d → ℝ) (a : ℝ) :
    transform M w (x + a • y) = transform M w x + a • transform M w y := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [transform,ih,h i]

def wordLinear (h : LinearAction M) (w : Word) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun := transform M w
  map_add' x y := by simpa using h.word w x y 1
  map_smul' a x := by
    have hz := h.word w 0 0 1
    simp at hz
    simpa [hz] using h.word w 0 x a

theorem transform_expand (h : LinearAction M) (w : Word) (x : Fin d → ℝ) (i : Fin d) :
    (∑ k, transform M w (Pi.single k (1:ℝ)) i * x k) = transform M w x i := by
  have hx : (∑ k, x k • (Pi.single k (1:ℝ) : Fin d → ℝ)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have t := congrArg (wordLinear h w) hx
  rw [map_sum] at t
  simp_rw [map_smul] at t
  have a := congrFun t i
  rw [Finset.sum_apply] at a
  simp only [Pi.smul_apply,smul_eq_mul] at a
  simpa only [mul_comm] using a

theorem transform_entry (h : Orth M) (w : Word) (i k : Fin d) :
    |transform M w (Pi.single k (1:ℝ)) i| ≤ 1 := by
  let x : Fin d → ℝ := Pi.single k 1
  have hs : (∑ j, x j ^ 2) = 1 := by simp [x,Pi.single_apply,ite_pow]
  have he : transform M w x i ^ 2 ≤ 1 := by
    rw [← hs, ← transform_sq h w x]
    exact Finset.single_le_sum (f := fun j => transform M w x j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  change |transform M w x i| ≤ 1
  nlinarith only [he,sq_abs (transform M w x i)]

#print axioms transform_entry
#print axioms transform_expand
end
end Bolza.Quasi.Mirrors
