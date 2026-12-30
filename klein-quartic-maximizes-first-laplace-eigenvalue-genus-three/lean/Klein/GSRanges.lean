import GSCompression
import GSScalar
import ClusterAssembly

/-! # Compression and the two pieces of the common budget

All eight low rows and high charges arise from the same coefficients.
Orthogonality is only imposed on the low restriction by a choice of
eigenbasis. The high sum uses the Parseval identity in that basis. -/
namespace Klein.Moments
open Finset Scalar
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 22000

variable {lam : ℕ → ℝ}

theorem cutoff_exists (ord : Monotone lam) (large : ∃ n, 2.698 ≤ lam n) :
    ∃ N : ℕ, (∀ i ∈ range N, lam i ≤ 2.698) ∧ ∀ i, 2.698 ≤ lam (i+N) := by
  classical
  refine ⟨Nat.find large,fun i hi => (lt_of_not_ge (Nat.find_min large (mem_range.mp hi))).le,
    fun i => (Nat.find_spec large).trans (ord (Nat.le_add_left _ i))⟩

theorem P_nonneg {x : ℝ} (lower : G ≤ x) (upper : x ≤ 2.698) : 0 ≤ P x := by
  have h : 2 ≤ x := le_trans (by norm_num [G]) lower
  have k := mul_nonneg (show 0 ≤ 3-x by linarith only [upper]) (sq_nonneg x)
  unfold P Scalar.F3
  linarith only [h,k,sq_nonneg x]

def amp (b : Basis8) (E : ℕ → V) (j i : ℕ) := coordinates b (E i) j

def power (b : Basis8) (E : ℕ → V) (j i : ℕ) := (amp b E j i)^2

def traceMass (E : ℕ → V) (i : ℕ) := ‖E i‖^2 / 8

theorem power_sum (b : Basis8) (E : ℕ → V) (i : ℕ) :
    ∑ j ∈ range 8, power b E j i = 8*traceMass E i := by
  unfold power amp traceMass
  rw [coordinates_sum]
  ring

theorem orthogonal_rows (E : ℕ → V) (N : ℕ)
    (g : ∀ i, G ≤ lam i) (cut : ∀ i ∈ range N, lam i ≤ 2.698) :
    ∃ (b : Basis8) (u : ℕ → ℕ → ℝ),
      (∀ j ∈ range 8, ∀ k ∈ range 8, k ≠ j →
        ∑ i ∈ range N, u j i * u k i = 0) ∧
      ∀ j ∈ range 8, ∀ i ∈ range N, u j i ^2 = P (lam i) * power b E j i := by
  obtain ⟨b,h⟩ := diagonalize E (fun i => P (lam i)) N
  refine ⟨b,fun j i => Real.sqrt (P (lam i)) * amp b E j i,?_,?_⟩
  · intro j hj k hk ne
    refine (sum_congr rfl ?_).trans (h j hj k hk ne)
    intro i hi
    unfold amp
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (P_nonneg (g i) (cut i hi)),mul_assoc]
  · intro j _ i hi
    rw [mul_pow,Real.sq_sqrt (P_nonneg (g i) (cut i hi))]
    rfl

theorem low_eq (lam : ℕ → ℝ) (b : Basis8) (E : ℕ → V) (N : ℕ) :
    (∑ j ∈ range 8, ∑ i ∈ range N, W (lam i)*power b E j i) =
    8 * (low lam (traceMass E) N (poly Signs.varianceT variance.tm) / allowance) := by
  rw [sum_comm,low,sum_div,mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← mul_sum,power_sum,W]
  ring

theorem W_nonneg {x : ℝ} (hx : G ≤ x) : 0 ≤ W x := by
  apply div_nonneg _ allowance_pos.le
  exact mul_nonneg (by exact_mod_cast (show 0 ≤ variance.tm by decide))
    (Signs.varianceT_sign _ _ (sub_nonneg.mpr hx) zero_le_one)

theorem charges {Q H : ℕ → ℝ} {E : ℕ → V} (b : Basis8) (N : ℕ)
    (ch : Channels lam Q (traceMass E) H) (g : ∀ i, G ≤ lam i) :
    ∃ c : ℕ → ℝ, (∑ j ∈ range 8, c j) = 8*charge lam (traceMass E) N ∧
    ∀ j ∈ range 8, HasSum
      (fun i => W (lam (i+N))*power b E j (i+N)) (c j) := by
  let term (j i : ℕ) := W (lam (i+N))*power b E j (i+N)
  have sum := ch.trace_summable.comp_injective (show Function.Injective
      (fun i : ℕ => i+N) from fun _ _ eq => Nat.add_right_cancel eq)
  have h : HasSum (fun i => ∑ j ∈ range 8, term j i) (8*charge lam (traceMass E) N) := by
    unfold charge
    apply ((sum.hasSum.div_const allowance).mul_left 8).congr_fun
    intro i
    unfold term
    simp only [Function.comp_apply]
    rw [← mul_sum,power_sum,W]
    ring
  have pos (j i : ℕ) : 0 ≤ term j i := mul_nonneg (W_nonneg (g _)) (sq_nonneg _)
  have k (j : ℕ) (hj : j ∈ range 8) : Summable (term j) :=
    Summable.of_nonneg_of_le (pos j)
      (fun i => single_le_sum (f:=fun n => term n i) (fun n _ => pos n i) hj) h.summable
  exact ⟨fun j => ∑' i, term j i,
    (hasSum_sum (f:=term) (fun j hj => (k j hj).hasSum)).unique h,fun j hj => (k j hj).hasSum⟩

#print axioms charges
#print axioms orthogonal_rows
end
end Klein.Moments
