import PeriodSymCircle
import PeriodGraphRotation

/-! Images of the regular lifts under (x,y) ↦ (i x, ζ y). The fourth
iterate exchanges the two sheets, as reflected by the common multiplier
ζ in the transformation of the differentials. -/
namespace Bolza.PC
open Filter Topology MeasureTheory
open Complex (I)
noncomputable section
set_option maxHeartbeats 450000

namespace Cycle

private def undo (x : ℂ) : ℂ := -I*x
private theorem undo_rot (x : ℂ) : undo (I*x) = x := by
  rw [undo,← mul_assoc,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
private theorem rot_undo (x : ℂ) : I*undo x = x := by
  rw [undo,← mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]

private theorem rot_branch {f : ℂ → ℂ} {x : ℂ} (b : Branch f x) :
    Branch (fun z => zeta * f (undo z)) (I*x) := by
  have d : DifferentiableAt ℂ undo (I*x) := by unfold undo; fun_prop
  have e : DifferentiableAt ℂ f (undo (I*x)) := by rw [undo_rot]; exact b.diff
  refine ⟨?_,differentiableAt_const zeta |>.mul (e.comp (I*x) d),?_⟩
  · rw [undo_rot]
    exact mul_ne_zero zeta_ne b.regular
  · have t : Tendsto undo (𝓝 (I*x)) (𝓝 x) := by
      have h := d.continuousAt.tendsto
      rw [undo_rot] at h
      exact h
    filter_upwards [t.eventually b.curve] with z hz
    have q : I * (undo z ^ 5) = z ^ 5 := by
      rw [← show I^5 = I by rw [pow_succ,Complex.I_pow_four,one_mul],← mul_pow,rot_undo]
    rw [mul_pow,zeta_sq,hz,mul_sub,q,rot_undo]

variable (γ : Cycle)

private theorem turn_d (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt γ.turnX (I * deriv γ.x t) t :=
  (γ.diff t ht).hasDerivAt.const_smul I

def turn : Cycle where
  x := γ.turnX
  y := γ.turnY
  diff := fun t ht => (γ.turn_d t ht).differentiableAt
  smooth := (continuousOn_const.mul γ.smooth).congr (fun t ht => (γ.turn_d t ht).deriv)
  lift := by
    intro t ht
    obtain ⟨f,b,hf⟩ := γ.lift t ht
    refine ⟨_,rot_branch b,?_⟩
    filter_upwards [hf] with s hs
    simp only [turnY,turnX,hs,Function.comp_apply,undo_rot]
  closedX := congrArg (I * ·) γ.closedX
  closedY := congrArg (zeta * ·) γ.closedY

theorem turn_period (h : ℕ) :
    γ.turn.period h 0 = (zeta * I^h) * γ.period h 0 := by
  rw [← pullPeriod_eq]
  unfold period form alpha pullPeriod
  simp only [Nat.cast_zero,mul_zero,zero_add,zpow_neg_one,zpow_natCast,div_eq_mul_inv]
  rfl

def turns : ℕ → Cycle
  | 0 => γ
  | n+1 => (turns n).turn

theorem turns_period (n h : ℕ) :
    (γ.turns n).period h 0 = (zeta * I^h)^n * γ.period h 0 := by
  induction n with
  | zero => rw [turns,pow_zero,one_mul]
  | succ n ih => rw [turns,turn_period,ih,← mul_assoc,← pow_succ']

end Cycle

theorem CircleCycle.turn {γ : Cycle} (hc : CircleCycle γ) : CircleCycle γ.turn := by
  intro t ht
  obtain ⟨u,w,hu,h4,e,hw⟩ := hc t ht
  refine ⟨I*u,w,?_,?_,?_,hw⟩
  · rw [norm_mul,Complex.norm_I,hu,one_mul]
  · rw [mul_pow,Complex.I_pow_four,h4,one_mul]
  · change I * γ.x t = _
    rw [e,mul_assoc]

def circles (i : Fin 4) := round.turns i.val

theorem circles_round (i : Fin 4) : CircleCycle (circles i) := by
  have a (n : ℕ) : CircleCycle (round.turns n) := by
    induction n with
    | zero => exact round_circle
    | succ _ ih => exact ih.turn
  exact a _

theorem circles_period (i : Fin 4) (h : ℕ) :
    (circles i).period h 0 = (zeta * I^h)^i.val * round.period h 0 :=
  round.turns_period i.val h

#print axioms circles_round
#print axioms circles_period
end
end Bolza.PC
