import GWeakRegular

/-! # Reduction to the unshifted Sobolev estimate

The usual estimate uses ‖Δu‖₂ + ‖u‖₂ on the right. The positive
Laplacian convention makes the cross term in ‖Δu + 2u‖₂² nonnegative,
so this suffices for the shifted estimate.
-/
namespace Bolza.Green
open MeasureTheory Quasi.Surface
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {p : X → ℂ → X}

local notation "j" => ContinuousMap.toLp 2 μ ℝ

/-- Continuous embedding of the smooth Laplacian domain in the supremum norm. -/
def SobolevEstimate (μ : Measure X) [IsFiniteMeasure μ] (p : X → ℂ → X) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ u v : C(X,ℝ), C2 p u → (∀ x, v x = lap p u x) →
    ‖u‖ ≤ K * (‖ContinuousMap.toLp 2 μ ℝ v‖ + ‖ContinuousMap.toLp 2 μ ℝ u‖)

theorem elliptic_of_sobolev (a : Calculus μ p) (h : SobolevEstimate μ p) :
    EllipticEstimate μ p := by
  obtain ⟨K,hK,bound⟩ := h
  refine ⟨2*K,by positivity,?_⟩
  intro u hu f hf
  let v : C(X,ℝ) := ⟨lap p u,(a.intrinsic _ hu).2.2⟩
  have pos : 0 ≤ ⟪j u,j v⟫_ℝ := by
    rw [lp_inner_integral]
    change 0 ≤ ∫ x, u x * lap p u x ∂μ
    rw [(a.green _ hu _ _ hu.cOne).2.2]
    exact integral_nonneg fun x => real_inner_self_nonneg
  have eq : f = j v + (2:ℝ) • j u := by
    rw [← map_smul,← map_add]
    apply Lp.ext
    exact hf.trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (v+(2:ℝ) • u)).symm
  have sq : ‖f‖^2 = ‖j v‖^2 + 4*⟪j u,j v⟫_ℝ + 4*‖j u‖^2 := by
    rw [eq,norm_add_sq_real,real_inner_smul_right,real_inner_comm (j v),
      norm_smul,Real.norm_eq_abs,abs_of_pos zero_lt_two]
    ring
  have small : ‖j u‖ ≤ ‖f‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [sq,pos,sq_nonneg ‖j v‖,sq_nonneg ‖j u‖]
  have large : ‖j v‖ ≤ ‖f‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    linarith only [sq,pos,sq_nonneg ‖j u‖]
  refine (bound u v hu (fun _ => rfl)).trans ?_
  rw [mul_comm (2:ℝ) K,mul_assoc,two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add large small) hK.le

#print axioms elliptic_of_sobolev
end
end Bolza.Green
