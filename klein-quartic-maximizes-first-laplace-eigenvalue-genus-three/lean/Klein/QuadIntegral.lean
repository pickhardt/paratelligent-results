import QuadPoly
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Gaussian moments and a polynomial correction

The Gaussian part is integrated on the entire half-line. A lower bound
for the discrepancy between that part and the target on (0,b] can be
integrated with integer arithmetic. No sampled values enter either step.
-/
namespace Klein.Quad
open Real Set MeasureTheory
set_option maxHeartbeats 2500000

def mom (n : ℕ) : List ℤ → ℤ
  | [] => 0
  | a::p => a * (2^n * (n.factorial : ℤ)) + mom (n+1) p

def whole (p : List ℤ) : ℤ := mom 0 p

def sec (n b d : ℕ) : List ℤ → ℤ
  | [] => 0
  | a::p => a * (b:ℤ)^n * ((d/n : ℕ) : ℤ) + sec (n+1) b d p

def sectionNum (b d : ℕ) (q : List ℤ) : ℤ := sec 2 b d q

noncomputable section
private def g (n : ℕ) (x : ℝ) : ℝ := x^(2*n+1) * exp (-(x^2)/2)

private theorem g_int (n : ℕ) : IntegrableOn (g n) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_sq (b:=(1/2:ℝ)) (by norm_num)
    (s:=((2*n+1:ℕ):ℝ)) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (by positivity))
  simp only [Real.rpow_natCast] at h
  have e : g n = (fun x : ℝ => x^(2*n+1) * exp (-(1/2) * x^2)) := by
    funext x; unfold g; congr 2; ring
  rw [e]; exact h

private theorem g_value (n : ℕ) :
    (∫ x in Ioi 0, g n x) = 2^n * (n.factorial : ℝ) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=((2:ℕ):ℝ)) (q:=((2*n+1:ℕ):ℝ))
    (b:=1/2) (by norm_num) (by exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (by positivity)) (by norm_num)
  simp only [Real.rpow_natCast] at h
  have e : g n = (fun x : ℝ => x^(2*n+1) * exp (-(1/2) * x^2)) := by
    funext x; unfold g; congr 2; ring
  rw [e,h]
  have a : (((2*n+1:ℕ):ℝ)+1) / ((2:ℕ):ℝ) = (n:ℝ)+1 := by push_cast; ring
  rw [neg_div,a,Gamma_nat_eq_factorial,Real.rpow_neg (by norm_num),
    ← Nat.cast_succ,Real.rpow_natCast]
  push_cast
  rw [one_div,inv_pow,inv_inv,pow_succ]
  ring

private theorem g_poly (p : List ℤ) (n : ℕ) :
    IntegrableOn (fun x => g n x * ev p (x^2)) (Ioi 0) ∧
    (∫ x in Ioi 0, g n x * ev p (x^2)) = (mom n p : ℝ) := by
  induction p generalizing n with
  | nil => simp [ev,mom]
  | cons a p ih =>
    have e : (fun x => g n x * ev (a::p) (x^2)) =
        fun x => (a:ℝ)*g n x + g (n+1) x * ev p (x^2) := by
      funext x
      simp only [ev,g,show 2*(n+1)+1 = 2*n+1+2 by omega,pow_add]
      ring
    rw [e]
    obtain ⟨i,j⟩ := ih (n+1)
    have hi := Integrable.const_mul (g_int n) (a:ℝ)
    refine ⟨Integrable.add hi i,?_⟩
    rw [integral_add hi i,integral_const_mul,g_value,j]
    simp [mom]

theorem gaussian (p : List ℤ) (D : ℝ) :
    IntegrableOn (fun x : ℝ => x * ev p (x^2) * exp (-(x^2)/2) / D) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), x * ev p (x^2) * exp (-(x^2)/2) / D) = (whole p : ℝ) / D := by
  have e : (fun x : ℝ => x * ev p (x^2) * exp (-(x^2)/2) / D) =
      fun x => g 0 x * ev p (x^2) / D := by
    funext x; simp [g]; ring
  rw [e]
  obtain ⟨i,j⟩ := g_poly p 0
  exact ⟨Integrable.div_const i D, by rw [integral_div,j]; rfl⟩

/-- Integrability for the signed Selberg identity integrand follows from the
Gaussian moment calculation and the global bound on the hyperbolic tangent. -/
theorem tanh_integrable (p : List ℤ) (D a : ℝ) :
    IntegrableOn (fun x : ℝ => x * ev p (x^2) * exp (-(x^2)/2) / D * tanh (a*x)) (Ioi 0) := by
  have hc : Continuous (fun x : ℝ => tanh (a*x)) := by
    simp_rw [tanh_eq_sinh_div_cosh]
    have ha : Continuous (fun x : ℝ => a * x) := continuous_const.mul continuous_id
    exact (continuous_sinh.comp ha).div (continuous_cosh.comp ha) (fun x => (cosh_pos _).ne')
  simp_rw [mul_comm _ (tanh _)]
  refine Integrable.bdd_mul (gaussian p D).1 hc.aestronglyMeasurable ⟨1, fun x => ?_⟩
  rw [Real.norm_eq_abs,tanh_eq_sinh_div_cosh,abs_div,abs_of_pos (cosh_pos _),
    div_le_iff₀ (cosh_pos _),one_mul,abs_le]
  exact ⟨neg_le.mp (by simpa only [sinh_neg,cosh_neg] using (sinh_lt_cosh (-(a*x))).le),
    (sinh_lt_cosh _).le⟩

private theorem primitive (q : List ℤ) (b d n : ℕ) (hd : 0 < d)
    (hdiv : ∀ k : ℕ, n+2 ≤ k → k < q.length+n+2 → k ∣ d) :
    IntervalIntegrable (fun x : ℝ => x^(n+1) * ev q x) volume 0 b ∧
    (∫ x in (0:ℝ)..b, x^(n+1) * ev q x) = (sec (n+2) b d q : ℝ) / d := by
  induction q generalizing n with
  | nil => simp [ev,sec]
  | cons a q ih =>
    simp only [List.length_cons] at hdiv
    have e : (fun x : ℝ => x^(n+1) * ev (a::q) x) =
        fun x => (a:ℝ) * x^(n+1) + x^(n+1+1) * ev q x := by
      funext x; simp only [ev,pow_succ]; ring
    rw [e]
    obtain ⟨i,j⟩ := ih (n+1) (fun k l h => hdiv k (by omega) (by omega))
    have hi : IntervalIntegrable (fun x : ℝ => (a:ℝ)*x^(n+1)) volume 0 b :=
      (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
    refine ⟨hi.add i,?_⟩
    rw [intervalIntegral.integral_add hi i,intervalIntegral.integral_const_mul,integral_pow,j,sec]
    have r := hdiv (n+2) le_rfl (by omega)
    simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_div_charZero r,
      zero_pow (by omega : n+1+1 ≠ 0),sub_zero,Nat.cast_add,Nat.cast_one]
    have dpos : 0 < (d:ℝ) := by positivity
    norm_num
    field_simp
    ring

theorem polynomial (q : List ℤ) (b d : ℕ) (E : ℝ) (hd : 0 < d)
    (hdiv : ∀ n ∈ List.range (q.length+2), 2 ≤ n → n ∣ d) :
    IntegrableOn (fun x : ℝ => x * ev q x / E) (Ioc 0 b) ∧
    (∫ x in Ioc (0:ℝ) b, x * ev q x / E) = (sectionNum b d q : ℝ) / d / E := by
  have h := primitive q b d 0 hd (fun k l u => hdiv k (List.mem_range.mpr u) l)
  have bpos : 0 ≤ (b:ℝ) := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le bpos,
      intervalIntegral.integral_of_le bpos] at h
  simp only [zero_add,pow_one] at h
  exact ⟨Integrable.div_const h.1 E, by rw [integral_div,h.2]; rfl⟩

theorem bound {f : ℝ → ℝ} (p q : List ℤ) (b d : ℕ) (D E : ℝ) (hd : 0 < d)
    (hdiv : ∀ n ∈ List.range (q.length+2), 2 ≤ n → n ∣ d) (h : IntegrableOn f (Ioi 0))
    (inner : ∀ x : ℝ, 0 < x → x ≤ b →
      f x + x * ev q x / E ≤ x * ev p (x^2) * exp (-(x^2)/2) / D)
    (outer : ∀ x : ℝ, b < x → f x ≤ x * ev p (x^2) * exp (-(x^2)/2) / D) :
    (∫ x in Ioi 0, f x) ≤ (whole p : ℝ) / D - (sectionNum b d q : ℝ) / d / E := by
  obtain ⟨gi,gv⟩ := gaussian p D
  obtain ⟨pi,pv⟩ := polynomial q b d E hd hdiv
  let z : ℝ → ℝ := fun x => x * ev q x / E
  have iz : IntegrableOn ((Ioc (0:ℝ) b).indicator z) (Ioi 0) := by
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Ioc,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Ioi_self]
    exact pi
  have v := setIntegral_mono_on (Integrable.add h iz) gi measurableSet_Ioi (by
    intro x hx
    change f x + (Ioc (0:ℝ) b).indicator z x ≤ _
    by_cases xb : x ≤ (b:ℝ)
    · rw [Set.indicator_of_mem (show x ∈ Ioc (0:ℝ) b from ⟨hx,xb⟩)]
      exact inner x hx xb
    · rw [Set.indicator_of_not_mem (show x ∉ Ioc (0:ℝ) b from fun q => xb q.2),add_zero]
      exact outer x (lt_of_not_ge xb))
  rw [← gv,← pv,le_sub_iff_add_le]
  change (∫ x in Ioi 0, f x + (Ioc (0:ℝ) b).indicator z x) ≤ _ at v
  rw [integral_add h iz,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr Ioc_subset_Ioi_self] at v
  exact v

#print axioms gaussian
#print axioms tanh_integrable
#print axioms polynomial
#print axioms bound
end
end Klein.Quad
