import ILadder

/-! The curvature commutator determines every lowering constant. -/
namespace Bolza.Crossing.Moment
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem dot_flip (μ : Measure X) (f g : X → ℂ) : dot μ f g = star (dot μ g f) := by
  simp only [dot,Complex.star_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_mul,Complex.conj_conj,mul_comm]

namespace Ladder
variable {A : Ladder μ} {u : ℕ → X → ℂ} (h : A.Generated u)
include h

theorem Generated.smooth (m : ℕ) : A.S (m+1) (u m) := by
  induction m with
  | zero => exact h.base
  | succ m ih => rw [← h.next]; exact A.up _ _ ih

theorem Generated.lower (m : ℕ) : A.L (m+1) (u m) = down m • u (m-1) := by
  induction m with
  | zero => simpa [down] using h.hol
  | succ m ih =>
    rw [← h.next,A.comm m _ (h.smooth m),Nat.add_sub_cancel]
    cases m with
    | zero =>
      have e := A.low 0 _ h.base
      rw [h.hol] at e
      have z := A.scale 0 _ 0 e
      simp only [smul_zero] at z
      rw [h.hol,z]
      norm_num [down]
    | succ m =>
      rw [ih,Nat.add_sub_cancel,A.scale _ _ _ (h.smooth m),h.next,← add_smul]
      congr 1
      unfold down
      push_cast
      ring

theorem Generated.tower_mul {v : ℕ → X → ℂ} (g : A.Generated v) (n : ℕ) :
    A.tower (u 0 * star (v 0)) n = u n * star (v 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [tower,ih,A.hol n _ _ (h.smooth _) g.base g.hol,h.next]

#print axioms Generated.lower
end Ladder
end
end Bolza.Crossing.Moment
