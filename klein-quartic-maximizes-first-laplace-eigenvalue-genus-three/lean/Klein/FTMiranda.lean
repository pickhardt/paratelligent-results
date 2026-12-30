import FTWalls
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform continuity passes the cubical count to the intermediate
value theorem for a real cube, using compactness only on the box. -/
namespace Klein.Cubical
open Finset
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

variable {ι : Type} [DecidableEq ι]
open Metric Set
noncomputable section

private def node (B : ℝ) (n : ℕ) (x : Grid ι) (i : ι) :=
  2 * B / n * (↑(min n (x i)) : ℝ) - B

variable [Fintype ι]

omit [DecidableEq ι] in
private theorem bound_node {B : ℝ} {n : ℕ} (hb : 0 < B)
    (hn : 0 < (n:ℝ)) (x : Grid ι) : node B n x ∈ closedBall 0 B := by
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hb.le]
  intro i
  rw [Real.norm_eq_abs,abs_le,node]
  have c : (↑(min n (x i)) : ℝ) ≤ n := by exact_mod_cast min_le_left _ _
  have s : 0 < 2*B/n := by positivity
  have a := mul_le_mul_of_nonneg_left c s.le
  rw [div_mul_cancel₀ _ hn.ne'] at a
  constructor
  · linarith only [mul_nonneg s.le (Nat.cast_nonneg (min n (x i)) : (0:ℝ) ≤ _)]
  · linarith only [a]

omit [DecidableEq ι] in
private theorem close_node {B δ : ℝ} {n : ℕ} (hb : 0 < B) (hn : 0 < (n:ℝ))
    (hd : 0 < δ) (h : 2 * B / n < δ) (x y : Grid ι) (b : ∀ i, x i < n)
    (d : ∀ i, y i = x i ∨ y i = x i + 1) :
    dist (node B n x) (node B n y) < δ := by
  rw [dist_eq_norm,pi_norm_lt_iff hd]
  intro i
  rw [Real.norm_eq_abs,Pi.sub_apply,node,node]
  rcases d i with e|e
  · rw [e,sub_self,abs_zero]
    exact hd
  · rw [e,min_eq_right (b i).le,min_eq_right (b i),Nat.cast_add,Nat.cast_one,abs_lt]
    constructor <;> linarith only [h,hd,show 0 < 2 * B / n by positivity]

private theorem sign_change {a b : ℝ}
    (h : (if b < 0 then (0:ℤ) else 1) ≠ (if a < 0 then (0:ℤ) else 1)) :
    |a| ≤ |a-b| := by
  rw [abs_le]
  split at h <;> split at h
  · exact (h rfl).elim
  · constructor <;> linarith [le_abs_self (a-b)]
  · constructor <;> linarith [neg_le_abs (a-b)]
  · exact (h rfl).elim

/-- Poincaré–Miranda on a finite cube. -/
theorem miranda {B : ℝ} (hb : 0 < B) (F : (ι → ℝ) → ι → ℝ)
    (hc : ContinuousOn F (closedBall 0 B))
    (walls : ∀ x ∈ closedBall (0:ι → ℝ) B, ∀ i, (x i = -B → F x i < 0) ∧
      (x i = B → 0 ≤ F x i)) :
    ∃ x ∈ closedBall (0:ι → ℝ) B, F x = 0 := by
  by_contra! miss
  have compact := isCompact_closedBall (0:ι → ℝ) B
  obtain ⟨ε,he,hr⟩ := compact.exists_forall_le' hc.norm
    (fun x hx => norm_pos_iff.mpr (miss x hx))
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous hc) ε he
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * B / δ)
  have hp : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have step : 2 * B / n < δ := (div_lt_iff₀ hp).mpr (by
    rw [mul_comm δ]; exact (div_lt_iff₀ hd).mp hn)
  let f : ι → Grid ι → ℤ := fun i x => if F (node B n x) i < 0 then 0 else 1
  have wf : Walls n f := by
    intro i x
    have w := walls _ (bound_node hb hp x) i
    constructor
    · intro lo
      exact if_pos (w.1 (by simp [node,lo]))
    · intro hi
      exact if_neg (not_lt.mpr (w.2 (by
        rw [node,hi,min_self,div_mul_cancel₀ _ hp.ne']
        ring)))
  obtain ⟨x,hx,all⟩ := discrete n f wf
  apply (not_lt.mpr (hr _ (bound_node hb hp x)))
  rw [pi_norm_lt_iff he]
  intro i
  obtain ⟨y,hy,hs⟩ := all i
  have q := hu _ (bound_node hb hp x) _ (bound_node hb hp y) (close_node hb hp hd step x y hx hy)
  rw [dist_eq_norm,pi_norm_lt_iff he] at q
  have e := q i
  rw [Real.norm_eq_abs,Pi.sub_apply] at e
  rw [Real.norm_eq_abs]
  exact lt_of_le_of_lt (sign_change hs) e

#print axioms miranda
end
end Klein.Cubical
