import TwentyAxesSpin
import TwentySix

/-! # Agreement of component axes with all 96 representatives -/
namespace Bolza.Quasi.Mirrors
noncomputable section
variable {d : ℕ}
theorem transform_append (M : Mat d) (w v : Word) (x : Fin d → ℝ) :
    transform M (w ++ v) x = transform M w (transform M v x) := by
  induction w <;> simp_all only [List.nil_append,List.cons_append,transform]

theorem transform_tail (M : Mat d) (B : ℂ → Fin d → ℝ)
    (h₀ : ∀ z, B (star z) = M 0 (B z)) (h₁ : ∀ z, B (spin z) = M 1 (B z))
    (k : Fin 16) (z : ℂ) :
    transform M (Flag.tail k) (B z) = B (diskSpin k z) := by
  have rep (n : ℕ) (w : ℂ) :
      transform M (List.replicate n 1) (B w) = B (spin^[n] w) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,transform,ih,Function.iterate_succ_apply',h₁]
  rw [Flag.tail,transform_append,diskSpin]
  by_cases e : k.val < 8
  · rw [if_pos e,if_pos e]
    exact rep _ z
  · rw [if_neg e,if_neg e,transform,transform,← h₀]
    exact rep _ (star z)

theorem axesT_word (i : Fin 3) (k : Fin 96) (z : ℂ) :
    (axesT i (Flag.split k).1).raw .T (diskSpin (Flag.split k).2 z) =
      transform T (Flag.word k) (bareT z) i := by
  rw [axesT_raw,Flag.word,Flag.form,transform_append,
    transform_tail T bareT bareT_star bareT_spin]

theorem axesU_word (i : Fin 4) (k : Fin 96) (z : ℂ) :
    (axesU i (Flag.split k).1).raw .U (diskSpin (Flag.split k).2 z) =
      transform U (Flag.word k) (bareU z) i := by
  rw [axesU_raw,Flag.word,Flag.form,transform_append,
    transform_tail U bareU bareU_star bareU_spin]

theorem axesE_word (i : Fin 2) (k : Fin 96) (z : ℂ) :
    (axesE i (Flag.split k).1).raw .E (diskSpin (Flag.split k).2 z) =
      transform E (Flag.word k) (bareE z) i := by
  rw [axesE_raw,Flag.word,Flag.form,transform_append,
    transform_tail E bareE bareE_star bareE_spin]

#print axioms axesT_word
#print axioms axesU_word
#print axioms axesE_word
end
end Bolza.Quasi.Mirrors
