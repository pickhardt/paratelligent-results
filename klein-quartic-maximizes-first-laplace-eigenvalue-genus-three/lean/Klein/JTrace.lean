import HBStress
import JBMetric

/-! # Restriction of the two-bank gradient

One decomposition separates the mirror banks from the other
edges. The second separates the two derivative components in each
fiber. Together these orthogonal sums supply both product estimates. -/
namespace Klein.Stability
open Finset MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {c : Calculus H}

structure TraceBanks (c : Calculus H) where
  K : Type
  [normed : NormedAddCommGroup K]
  [inner : InnerProductSpace ℂ K]
  restriction : H →ₗ[ℝ] H
  complement : H →ₗ[ℝ] H
  split : ∀ x, ‖c.q x‖^2 = ‖restriction x‖^2 + ‖complement x‖^2
  coord : Bool → ℕ → H →ₗ[ℝ] K
  decode : ∀ x, ‖x‖^2 =
    (∑ i ∈ range 8, ‖coord false i x‖^2) + ∑ i ∈ range 8, ‖coord true i x‖^2

namespace TraceBanks
attribute [local instance] TraceBanks.normed TraceBanks.inner
variable (r : TraceBanks c)

def matrix (p q : Bool) : H →ₗ[ℝ] H →ₗ[ℝ] Column.CMat where
  toFun x := {
    toFun y := fun i j => ⟪r.coord q j y,r.coord p i x⟫_ℂ
    map_add' := by intros; ext i j : 2; simp [inner_add_left]
    map_smul' := by
      intros
      ext i j : 2
      simp [← Complex.coe_smul,inner_smul_left,Complex.real_smul]
  }
  map_add' := by intros; ext y i j : 3; simp [inner_add_right]
  map_smul' := by
    intros
    ext y i j : 3
    simp [← Complex.coe_smul,inner_smul_right,Complex.real_smul]

theorem bound (p : Bool) (x : H) : ∑ i ∈ range 8, ‖r.coord p i x‖^2 ≤ ‖x‖^2 := by
  rw [r.decode]
  cases p
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
  · exact le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)

def product (p q : Bool) : Product H where
  pair := r.matrix p q
  row x i := ‖r.coord p i x‖
  col y j := ‖r.coord q j y‖
  rows := r.bound p
  cols := r.bound q
  cauchy x y i _ j _ := (norm_inner_le_norm (r.coord q j y) (r.coord p i x)).trans_eq (mul_comm _ _)

def mirror : Mirror c where
  tn := r.product false true
  nt := r.product true false
  restrict := r.restriction
  trace x := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [r.split]
    exact le_add_of_nonneg_right (sq_nonneg _)

#print axioms mirror
end TraceBanks
end
end Klein.Stability
