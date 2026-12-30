import MirrorComputeDefs
import RadialTile
import MirrorMathAnalytic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform bound on all terms outside the rectangular truncation.
The one-variable disk powers have Cauchy bound (100/65)^k. Sum each
channel before taking the reflection, using the exact radial checks. -/
namespace Bolza.Mirror
open Finset Radial
noncomputable section
set_option maxHeartbeats 2300000

private def familyOf (i : ℕ) : Family :=
  if i < 3 then Family.T else if i < 7 then Family.U else Family.E

private theorem members : ∀ i : Fin 9, (input i.val).2 ∈ (familyOf i.val).entries ∧ (input i.val).1 = (familyOf i.val).idx := by
  decide +kernel

private theorem channel_coeff {i : ℕ} (hi : i < 9) :
    (input i).2.2.length ≤ 11 ∧ ∀ a ∈ (input i).2.2, ∀ n < 25,
    |coeff (input i).1 a.1 a.2 n| ≤ 20 := by
  have e : (input i).2 ∈ (familyOf i).entries := (members ⟨i,hi⟩).1
  have cnt : ∀ t : Family, ∀ w ∈ t.entries, w.2.length ≤ 11 := by
    intro t; cases t <;> decide
  refine ⟨cnt _ _ e, ?_⟩
  intro a ha n hn
  have occ : a ∈ (familyOf i).entries.flatMap Prod.snd :=
    List.mem_flatMap.mpr ⟨_,e,ha⟩
  have h := List.all_eq_true.mp (familyOf i).checked a occ
  have r : (input i).1 = (familyOf i).idx := (members ⟨i,hi⟩).2
  rw [r]
  exact (checks _ _ _ h).1 n (by omega)

private theorem phase_norm (r : Option ℕ) (a : ℕ) : ‖phase r a‖ = 1 := by
  cases r with
  | none => simp [phase]
  | some q => simp only [phase]; split <;> simp

private theorem list_norm {α : Type} (L : List α) {f : α → ℂ} {K : ℝ}
    (h : ∀ x ∈ L, ‖f x‖ ≤ K) :
    ‖(L.map f).sum‖ ≤ L.length * K := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (norm_add_le _ _).trans (by
      linarith only [h a (List.mem_cons_self ..),ih (fun x hx => h x (List.mem_cons_of_mem _ hx))])

variable (power_bound : ∀ j : ℕ, j < 4 → ∀ n k : ℕ, ‖power j n k‖ ≤ (100/65:ℝ)^k)
include power_bound

private theorem stage_bound (j : ℕ) (hj : j < 4) (i : ℕ) (hi : i < 9)
    (k n : ℕ) (hn : n < 25) :
    ‖stage j i k n‖ ≤ 110 * (100/65:ℝ)^k := by
  have q := channel_coeff hi
  unfold stage
  refine le_trans (list_norm _ (K := 10 * (100/65:ℝ)^k) ?bounds) ?_
  case bounds =>
    intro a ha
    rw [factor,norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul (by linarith only [q.2 a ha n hn]) (power_bound j hj _ _)
      (norm_nonneg _) (by norm_num)
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have d : ((input i).2.2.length:ℝ) ≤ 11 := by exact_mod_cast q.1
    linarith only [d]

private theorem initial_bound (j : ℕ) (hj : j < 4) (i : ℕ) (hi : i < 9)
    (k l : ℕ) : ‖initial j i k l‖ ≤ 2750 * (100/65:ℝ)^(k+l) := by
  unfold initial
  apply le_trans (norm_sum_le _ _)
  calc
    _ ≤ ∑ _n ∈ range 25, 110 * (100/65:ℝ)^(k+l) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul,norm_star,pow_add,← mul_assoc]
      exact mul_le_mul (stage_bound power_bound j hj i hi k n (mem_range.mp hn))
        (power_bound j hj n l) (norm_nonneg _) (by positivity)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

private theorem hermitian_bound (j : ℕ) (hj : j < 4) (i : ℕ) (hi : i < 9)
    (k l : ℕ) : ‖hermitian j i k l‖ ≤ 5500 * (100/65:ℝ)^(k+l) := by
  unfold hermitian
  apply (norm_add_le _ _).trans
  rw [norm_star]
  have t := initial_bound power_bound j hj i hi l k
  rw [Nat.add_comm l k] at t
  linarith only [t, initial_bound power_bound j hj i hi k l]

omit power_bound in
private theorem rot_consts : ‖ct‖ ≤ 2 ∧ ‖st‖ ≤ 2 ∧ ‖third‖ ≤ 2 ∧ ‖half‖ ≤ 2 := by
  simp only [ct,st,third,half,Complex.norm_real,Real.norm_eq_abs,abs_le]
  have f (n : ℝ) (hn : n ≤ 9) : Real.sqrt n ≤ 3 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h6 := f 6 (by norm_num)
  have h2 := f 2 (by norm_num)
  have h3 := f 3 (by norm_num)
  have a := Real.sqrt_nonneg 6
  have b := Real.sqrt_nonneg 2
  have c := Real.sqrt_nonneg 3
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

omit power_bound in
private theorem rotated_bound (f : ℕ → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ a < 9, ‖f a‖ ≤ K) (i : ℕ) : ‖rotated f i‖ ≤ 4*K := by
  have m {a : ℂ} (e : ‖a‖ ≤ 2) {n : ℕ} (hn : n < 9) : ‖a * f n‖ ≤ 2*K := by
    rw [norm_mul]; exact mul_le_mul e (h n hn) (norm_nonneg _) (by norm_num)
  have s {a b : ℂ} (ha : ‖a‖ ≤ 2*K) (hb : ‖b‖ ≤ 2*K) :
      ‖a+b‖ ≤ 4*K := (norm_add_le _ _).trans (by linarith only [ha,hb])
  have t {a b : ℂ} (ha : ‖a‖ ≤ 2*K) (hb : ‖b‖ ≤ 2*K) :
      ‖a-b‖ ≤ 4*K := (norm_sub_le _ _).trans (by linarith only [ha,hb])
  obtain ⟨c,u,v,w⟩ := rot_consts
  match i with
  | 0 => rw [rotated,norm_neg]; linarith only [h 2 (by decide),hK]
  | 1 => rw [rotated]; linarith only [h 1 (by decide),hK]
  | 2 => rw [rotated,norm_neg]; linarith only [h 0 (by decide),hK]
  | 3 => exact s (m c (n:=3) (by decide)) (m u (n:=5) (by decide))
  | 4 => exact s (m u (n:=4) (by decide)) (m c (n:=6) (by decide))
  | 5 => exact t (m u (n:=3) (by decide)) (m c (n:=5) (by decide))
  | 6 => exact t (m c (n:=4) (by decide)) (m u (n:=6) (by decide))
  | 7 =>
    rw [rotated]
    apply s
    · rw [norm_neg]; exact m w (n:=7) (by decide)
    · exact m v (n:=8) (by decide)
  | _+8 => exact s (m v (n:=7) (by decide)) (m w (n:=8) (by decide))

theorem D_bound_of_power (j : ℕ) (hj : j < 4) (i : ℕ) (hi : i < 9) (k l : ℕ) :
    ‖D j i k l‖ ≤ 10^6 * (100/65:ℝ)^(k+l) := by
  have v := hermitian_bound power_bound j hj i hi k l
  have w := rotated_bound (fun a => hermitian j a l k)
    (5500 * (100/65:ℝ)^(l+k)) (by positivity) (fun a ha => hermitian_bound power_bound j hj a ha l k) i
  rw [Nat.add_comm l k] at w
  unfold D
  apply (norm_sub_le _ _).trans
  have x : 0 ≤ (100/65:ℝ)^(k+l) := by positivity
  split
  · linarith only [v,w,x]
  · rw [norm_neg]; linarith only [v,w,x]
#print axioms D_bound_of_power
end
end Bolza.Mirror
