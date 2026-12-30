import UTrial
import UNamed

/-! A side label selects exactly the corresponding fixed line or circle
in the angular coordinates of the analytic trial calculation. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open scoped ComplexConjugate
open Column (edgeP t₀)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 29000

def onEdge (n : Fin 3) (z : ℂ) : Prop :=
  match n with
  | 0 => Real.cos t₀*z.im = Real.sin t₀*z.re
  | 1 => z.im = 0
  | _ => 2*z.re = Real.sqrt (t eta^2-3)*(1+‖z‖^2)

private theorem real_edge {z : ℂ} (hz : ‖z‖ < 1) :
    conj (swap z) = swap z ↔ z.im = 0 := by
  have n : 1-edgeP^2 ≠ 0 := by nlinarith only [edge_range.1,edge_range.2]
  have e : conj (swap z) = swap z ↔ (swap z).im = 0 := by
    rw [Complex.ext_iff,Complex.conj_re,Complex.conj_im]
    constructor
    · intro h
      linarith only [h.2]
    · intro h
      simp [h]
  rw [e,←mul_eq_zero_iff_right (swap_pos hz).ne',(swap_coord hz).2,mul_eq_zero_iff_left n]

private theorem circle_edge {z : ℂ} (hz : ‖z‖ < 1) :
    -conj (swap z) = swap z ↔ 2*z.re = Real.sqrt (t eta^2-3)*(1+‖z‖^2) := by
  have a : -conj (swap z) = swap z ↔ (swap z).re = 0 := by
    rw [Complex.ext_iff,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im]
    constructor
    · intro h
      linarith only [h.1]
    · intro h
      simp [h]
  rw [a,←mul_eq_zero_iff_right (swap_pos hz).ne',swap_circle hz,
    mul_eq_zero_iff_left (by positivity),sub_eq_zero,eq_comm]

theorem wall_iff (n : Fin 3) {z : ℂ} (hz : ‖z‖ < 1) :
    (DeckFrame.wall n).atZ (swap z) = swap z ↔ onEdge n z := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl|rfl|rfl
  · have h : 4*(1-edgeP^2) ≠ 0 := by nlinarith only [edge_range.1,edge_range.2]
    change DeckFrame.w0.atZ (swap z) = swap z ↔ Real.cos t₀*z.im = Real.sin t₀*z.re
    rw [DeckFrame.wall0,side_fixed (swap_maps hz),eq_comm,←sub_eq_zero,
      ←mul_eq_zero_iff_right (swap_pos hz).ne',swap_angle hz,mul_eq_zero_iff_left h,
      sub_eq_zero,eq_comm]
  · change DeckFrame.w1.atZ (swap z) = swap z ↔ z.im = 0
    rw [DeckFrame.wall1,real_edge hz]
  · change DeckFrame.w2.atZ (swap z) = swap z ↔
      2*z.re = Real.sqrt (t eta^2-3)*(1+‖z‖^2)
    rw [DeckFrame.wall2,circle_edge hz]

#print axioms wall_iff

end
end Klein.Stability.Tiles.Triangulation.Hurwitz
