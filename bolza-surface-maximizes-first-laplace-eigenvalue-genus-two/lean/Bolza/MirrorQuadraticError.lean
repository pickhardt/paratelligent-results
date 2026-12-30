import MirrorQuadratic
import MirrorMathPower
import Mathlib.Tactic.GCongr

/-! Holomorphic error on each of the four disks. The reflected function is
evaluated at −conj v before conjugating the value and applying the three
component signs. The finite tests and a uniform Cauchy majorant give a
single norm estimate including the discarded terms. -/
namespace Bolza.Mirror.Q
open Finset
noncomputable section
set_option maxHeartbeats 2500000

def derivSq (j : ℕ) (z : ℂ) : ℂ :=
  let a := (denom j z)⁻¹
  let d := 1 - p*p
  ((d*d:ℝ):ℂ) * ((a*a)*(a*a))

def geometric (j i : ℕ) (z : ℂ) : ℂ :=
  component (fun m => chart j z ^ m) i * derivSq j z

def delta (j i : ℕ) (z : ℂ) : ℂ :=
  let u := star (geometric j (2-i) (-star z))
  geometric j i z - (if i=1 then -u else u)

theorem geometric_eval (j i : ℕ) (z : ℂ) :
    geometric j i z = (if i=0 then Radial.q₁ (chart j z) else
      if i=1 then Radial.q₂ (chart j z) else Radial.q₃ (chart j z)) *
      ((1-(p:ℂ)^2)^2 / (denom j z)^4) := by
  unfold geometric
  rw [component_eval]
  unfold derivSq
  push_cast
  rw [div_eq_mul_inv,← inv_pow]
  ring

private theorem block_rep (j : ℕ) (hj : j < 4) (m : ℕ) (s : List ℤ) :
    Rep (fun k => block (fun n => power j n k) m s)
      (fun z => block (fun n => chart j z ^ n) m s) := by
  induction s generalizing m with
  | nil =>
    intro z hz
    simp only [block,zero_mul,norm_zero]
    exact ⟨summable_zero,hasSum_zero⟩
  | cons a t ih =>
    exact ((power_rep j hj m).scale (decimal a : ℂ)).add (ih _)

theorem pulled_rep (j : ℕ) (hj : j < 4) (i : ℕ) :
    Rep (pulled j i) (geometric j i) := by
  have unit := unit_rep j hj
  have js : Rep (jac j) (derivSq j) :=
    ((unit.mul unit).mul (unit.mul unit)).scale ((((1-p*p)*(1-p*p)):ℝ):ℂ)
  have a := block_rep j hj 0 qa
  have b := block_rep j hj 4 qb
  have u : Rep (raw j i) (fun z => component (fun m => chart j z ^ m) i) := by
    by_cases e : i=0
    · simp only [raw,component,e,if_true]
      exact a.add b
    by_cases d : i=1
    · simp only [raw,component,e,d,if_true,if_false]
      simpa only [neg_one_mul,sub_eq_add_neg] using
        ((a.add (b.scale (-1))).scale (-Complex.I))
    · have eraw : raw j i = fun k => block (fun n => power j n k) 2 qc := by
        funext k
        simp only [raw,component,e,d,if_false]
      rw [eraw]
      simp only [component,e,d,if_false]
      exact block_rep j hj 2 qc
  exact u.mul js

private def size (l : List ℤ) := (l.map fun a => |decimal a|).sum

private theorem size_bound : size qa + size qb ≤ 100 ∧ size qc ≤ 100 := by
  norm_num [size,qa,qb,qc,decimal,abs_div]

private theorem block_le {f : ℕ → ℂ} (h : ∀ m, ‖f m‖ ≤ 1) (m : ℕ) (l : List ℤ) :
    ‖block f m l‖ ≤ size l := by
  induction l generalizing m with
  | nil => simp [block,size]
  | cons a l ih =>
    rw [block]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (h m)) (ih _)

private theorem component_le {f : ℕ → ℂ} (h : ∀ m, ‖f m‖ ≤ 1) (i : ℕ) :
    ‖component f i‖ ≤ 100 := by
  have e := (add_le_add (block_le h 0 qa) (block_le h 4 qb)).trans size_bound.1
  simp only [component]
  split
  · exact (norm_add_le _ _).trans e
  · split
    · rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
      exact (norm_sub_le _ _).trans e
    · exact (block_le h 2 qc).trans size_bound.2

private theorem geometric_le (j : ℕ) (hj : j < 4) (i : ℕ) (z : ℂ)
    (hz : ‖z‖ ≤ 65/100) : ‖geometric j i z‖ ≤ 1600 := by
  have u : ‖(denom j z)⁻¹‖ ≤ 2 := by
    rw [norm_inv,inv_eq_one_div]
    have a := denom_ge j hj (show ‖z‖ ≤ 66/100 by linarith)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have a : ‖((1-p*p:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    have hp : ‖(p:ℂ)‖ ≤ 1 := by
      have u := chart_le 0 (by decide) (z := -center 0) (by
        rw [norm_neg]
        exact (center_norm 0 (by decide)).trans (by norm_num))
      simpa [chart,denom] using u
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le] at hp
    constructor <;> nlinarith [hp.1,hp.2]
  have q : ‖component (fun m => chart j z ^ m) i‖ ≤ 100 :=
    component_le (fun m => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (chart_le j hj hz)) i
  have d : ‖derivSq j z‖ ≤ 16 := by
    unfold derivSq
    simp only [Complex.ofReal_mul,norm_mul]
    have d₂ := mul_le_mul a a (norm_nonneg _) (by norm_num)
    have u₂ := mul_le_mul u u (norm_nonneg _) (by norm_num)
    have u₄ := mul_le_mul u₂ u₂ (by positivity) (by norm_num)
    exact (mul_le_mul d₂ u₄ (by positivity) (by norm_num)).trans (by norm_num)
  unfold geometric
  rw [norm_mul]
  exact (mul_le_mul q d (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem D_bound (j : ℕ) (hj : j < 4) (i k : ℕ) :
    ‖D j i k‖ ≤ 10^6 * (100/65:ℝ)^k := by
  have b (r : ℕ) := (pulled_rep j hj r).cauchy (geometric_le j hj r) k
  have u : 0 ≤ (100/65:ℝ)^k := by positivity
  simp only [D]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  split <;> simp only [norm_neg,Complex.star_def,Complex.norm_conj] <;> linarith only [b i,b (2-i),u]

private theorem reflection {f : T} {w v : ℂ} (h : HasSum (fun k => f k * (-star v)^k) w) :
    HasSum (fun k => (-1:ℂ)^k * star (f k) * v^k) (star w) := by
  convert h.star using 1
  funext k
  rw [star_mul,star_pow,star_neg,star_star,neg_eq_neg_one_mul v,mul_pow]
  ring

theorem delta_sum (j : ℕ) (hj : j<4) (i : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 66/100) :
    HasSum (fun k => D j i k * v^k) (delta j i v) := by
  have a := (pulled_rep j hj i v hv).2
  have b := reflection (v:=v) (f:=pulled j (2-i))
    ((pulled_rep j hj (2-i) (-star v) (by simpa only [norm_neg,Complex.star_def,Complex.norm_conj] using hv)).2)
  by_cases e : i=1
  · simpa only [D,delta,e,if_true,sub_mul,mul_neg,neg_mul] using a.sub b.neg
  · simpa only [D,delta,e,if_false,sub_mul] using a.sub b

theorem delta_le (j : ℕ) (hj : j < 4) (i : ℕ) {v : ℂ} (hv : ‖v‖ ≤ radius j) :
    ‖delta j i v‖ / 4 ≤ cost j i := by
  have hi : radius j < 18/100 := by
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with e|e|e|e <;> subst j <;>
      norm_num [radius,numer]
  have val := delta_sum j hj i (v:=v) (by linarith)
  have e (n : ℕ) : ‖D j i (n+56)*v^(n+56)‖ ≤ 1/10^20 * (18/65:ℝ)^n := by
    rw [norm_mul,norm_pow]
    apply (mul_le_mul (D_bound j hj i (n+56)) (pow_le_pow_left₀ (norm_nonneg _) (hv.trans hi.le) _)
      (by positivity) (by positivity)).trans
    rw [mul_assoc,← mul_pow,show (100/65:ℝ)*(18/100) = 18/65 by norm_num,
      add_comm n 56,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have g := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 18/65 by norm_num)
    (by norm_num)).mul_left (1/10^20)
  have s : Summable fun n => D j i (n+56)*v^(n+56) := Summable.of_norm_bounded _ g.summable e
  have rest := (norm_tsum_le_tsum_norm s.norm).trans
    ((s.norm.tsum_le_tsum e g.summable).trans g.tsum_eq.le)
  have sm : ‖∑ k ∈ range 56, D j i k*v^k‖ ≤ ∑ k ∈ range 56, ‖D j i k‖*radius j^k := by
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun k _ => ?_
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv k) (norm_nonneg _)
  rw [← val.tsum_eq, ← val.summable.sum_add_tsum_nat_add 56]
  unfold cost
  have b := (norm_add_le _ _).trans (add_le_add sm rest)
  linarith only [b]

theorem disk_error (j : ℕ) (hj : j < 4) {v : ℂ} (hv : ‖v‖ ≤ radius j) :
    (∑ i ∈ range 3, ‖delta j i v‖/4) ≤ 1/10^11 := by
  apply le_trans _ (finite j hj)
  exact sum_le_sum fun i _ => delta_le j hj i hv

#print axioms D_bound
#print axioms disk_error
end
end Bolza.Mirror.Q
