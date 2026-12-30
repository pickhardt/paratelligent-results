import TwentyAxesWord
import EighteenModesMirror

/-! # The mirror discrepancy in transported coordinates

The local error is the field here minus the reflected field there.
For the change from the current chart to the neighboring chart the
order is reversed. Pair the local error with the negative of the
transporting row, extended by zero outside the family. -/
namespace Bolza.Quasi.Mirrors
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 13000

variable {d : ℕ}

private theorem error_row (M : Mat d) (ortho : Orth M) (lin : LinearAction M)
    (B : ℂ → Fin d → ℝ) (start : ℕ)
    (agree : ∀ (w : ℂ) (k : Fin d), (Mirror.error (start + k.val) w).re =
      B (Mirror.mobius w) k - M 2 (B (Mirror.mobius (-star w))) k)
    (g : Word) (i : Fin d) :
    ∃ h : ℕ → ℝ, (∀ k, ‖h k‖ ≤ 1) ∧ ∀ w : ℂ,
      transform M (g ++ [2]) (B (Mirror.mobius (-star w))) i -
        transform M g (B (Mirror.mobius w)) i = Mirror.vector start d h w := by
  let h : ℕ → ℝ := fun k =>
    if hk : k < d then -transform M g (Pi.single (⟨k,hk⟩ : Fin d) (1:ℝ)) i else 0
  refine ⟨h,?_,?_⟩
  · intro k
    by_cases hk : k < d
    · rw [show h k = _ from dif_pos hk,norm_neg,Real.norm_eq_abs]
      exact transform_entry ortho _ _ _
    · simp [h,hk]
  · intro w
    rw [transform_append,transform,transform,← transform_expand lin g,← transform_expand lin g,
      ← Finset.sum_sub_distrib,Mirror.vector,← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [agree w k,smul_eq_mul]
    simp only [h,dif_pos k.isLt,Fin.eta]
    ring

private theorem two_ne_zero_fin : (2 : Fin 3) ≠ 0 := by decide
private theorem two_ne_one_fin : (2 : Fin 3) ≠ 1 := by decide
attribute [local simp] two_ne_zero_fin two_ne_one_fin

private theorem component0 (w : ℂ) : Mirror.channel 0 w = (bareT w 0 : ℂ) := by
  rw [Mirror.channel_eq]
  rfl

private theorem component1 (w : ℂ) : Mirror.channel 1 w = (bareT w 1 : ℂ) := by
  rw [Mirror.channel_eq]
  rfl

private theorem component2 (w : ℂ) : Mirror.channel 2 w = (bareT w 2 : ℂ) := by
  rw [Mirror.channel_eq]
  rfl

private theorem agreeT (w : ℂ) (k : Fin 3) :
    (Mirror.error (0 + k.val) w).re =
      bareT (Mirror.mobius w) k - T 2 (bareT (Mirror.mobius (-star w))) k := by
  fin_cases k <;> norm_num [Mirror.error,Mirror.rotated,component0,component1,component2,
    T,mThree]
  all_goals rfl

theorem errorT (g : Word) (i : Fin 3) :
    ∃ h : ℕ → ℝ, (∀ k, ‖h k‖ ≤ 1) ∧ ∀ w : ℂ,
      transform T (g ++ [2]) (bareT (Mirror.mobius (-star w))) i -
        transform T g (bareT (Mirror.mobius w)) i =
          Mirror.vector (Mirror.offset .T) (Radial.Family.entries .T).length h w :=
  error_row T orthT linearT bareT 0 agreeT g i

private theorem component3 (w : ℂ) : Mirror.channel 3 w = (bareU w 0 : ℂ) := by
  rw [Mirror.channel_eq]
  rfl

private theorem component4 (w : ℂ) : Mirror.channel 4 w = (bareU w 1 : ℂ) := by
  rw [Mirror.channel_eq]
  rfl

private theorem component5 (w : ℂ) : Mirror.channel 5 w = (bareU w 2 : ℂ) := by
  rw [Mirror.channel_eq]
  rfl

private theorem component6 (w : ℂ) : Mirror.channel 6 w = (bareU w 3 : ℂ) := by
  rw [Mirror.channel_eq]
  rfl

private theorem agreeU (w : ℂ) (k : Fin 4) :
    (Mirror.error (3 + k.val) w).re =
      bareU (Mirror.mobius w) k - U 2 (bareU (Mirror.mobius (-star w))) k := by
  fin_cases k <;> norm_num [Mirror.error,Mirror.rotated,component3,component4,component5,component6,
    U,mFour,mLast,Mirror.ct,Mirror.st,c,s]
  all_goals rfl

theorem errorU (g : Word) (i : Fin 4) :
    ∃ h : ℕ → ℝ, (∀ k, ‖h k‖ ≤ 1) ∧ ∀ w : ℂ,
      transform U (g ++ [2]) (bareU (Mirror.mobius (-star w))) i -
        transform U g (bareU (Mirror.mobius w)) i =
          Mirror.vector (Mirror.offset .U) (Radial.Family.entries .U).length h w :=
  error_row U orthU linearU bareU 3 agreeU g i

private theorem component7 (w : ℂ) : Mirror.channel 7 w = (bareE w 0 : ℂ) := by
  rw [Mirror.channel_eq]
  rfl

private theorem component8 (w : ℂ) : Mirror.channel 8 w = (bareE w 1 : ℂ) := by
  rw [Mirror.channel_eq]
  rfl

private theorem agreeE (w : ℂ) (k : Fin 2) :
    (Mirror.error (7 + k.val) w).re =
      bareE (Mirror.mobius w) k - E 2 (bareE (Mirror.mobius (-star w))) k := by
  fin_cases k <;> norm_num [Mirror.error,Mirror.rotated,component7,component8,
    E,Mirror.half,Mirror.third,e]

theorem errorE (g : Word) (i : Fin 2) :
    ∃ h : ℕ → ℝ, (∀ k, ‖h k‖ ≤ 1) ∧ ∀ w : ℂ,
      transform E (g ++ [2]) (bareE (Mirror.mobius (-star w))) i -
        transform E g (bareE (Mirror.mobius w)) i =
          Mirror.vector (Mirror.offset .E) (Radial.Family.entries .E).length h w :=
  error_row E orthE linearE bareE 7 agreeE g i

#print axioms errorT
#print axioms errorU
#print axioms errorE
end
end Bolza.Quasi.Mirrors
