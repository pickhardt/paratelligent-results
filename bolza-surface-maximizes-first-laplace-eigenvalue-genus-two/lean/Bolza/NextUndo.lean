import NextDeck

/-! # Opposite directions give inverse disk translations -/
namespace Bolza.Quasi.Mirrors.Oct

theorem dir_opposite (j : Fin 8) : dir (j+4) = -dir j := by
  have h := spin_four (dir j)
  simp only [dir_spin] at h
  rw [show j+4 = j+1+1+1+1 by fin_cases j <;> rfl]
  exact h

theorem move_undo (j : Fin 8) {z : ℂ} (hz : ‖z‖ < 1) : move (j+4) (move j z) = z := by
  have d : move j z * (1 + star (dir j)*z) = z + dir j :=
    div_mul_cancel₀ _ (move_den j hz)
  have e := move_den (j+4) (move_small j hz)
  rw [move,shift,div_eq_iff e,dir_opposite,star_neg]
  linear_combination d

#print axioms move_undo
end Bolza.Quasi.Mirrors.Oct
