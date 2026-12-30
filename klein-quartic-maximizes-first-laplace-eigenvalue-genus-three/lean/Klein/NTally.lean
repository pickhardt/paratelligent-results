import NExact

/-! # The number of eigenvalues, from the lengths of the short geodesics
The Selberg formula for the three test functions of `NExact`. -/
namespace Klein.Exact
open Quad Real Finset MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- Exactly 21 primitive geodesics have the least length, and the others are longer than 5.2. -/
structure ShortList (l : ℕ → ℝ) (L : ℝ) : Prop where
  low : 3.93594 ≤ L
  high : L ≤ 3.93595
  list : ∃ s : Finset ℕ, s.card = 21 ∧ (∀ i ∈ s, l i = L) ∧ ∀ i, i ∉ s → 5.2 ≤ l i

variable {lam l : ℕ → ℝ} {L : ℝ}

theorem ShortList.least (h : ShortList l L) (i : ℕ) : 3.9 ≤ l i := by
  obtain ⟨s,-,a,b⟩ := h.list
  by_cases m : i ∈ s
  · rw [a i m]; linarith [h.low]
  · linarith [b i m]

theorem ShortList.multiple (h : ShortList l L) (p : ℕ × ℕ) : 5.2 ≤ ((p.2:ℝ)+2)*l p.1 := by
  have := h.least p.1
  nlinarith [show (0:ℝ) ≤ p.2 from p.2.cast_nonneg]

/-- The geometric side separates into the 21 least lengths and a part of known sign. -/
theorem geometric_split {u w : ℝ → ℝ} {I : ℝ} (a : Selberg lam l u w I) (h : ShortList l L) :
    ∃ r p : ℝ, u 0 + (∑' i, u (lam i)) - I = 21*w L + r + p ∧ ((∀ x, 5.2 ≤ x → w x ≤ 0) → r ≤ 0 ∧ p ≤ 0) ∧
      ((∀ x, 5.2 ≤ x → 0 ≤ w x) → 0 ≤ r ∧ 0 ≤ p) := by
  obtain ⟨s,n,e,o⟩ := h.list
  refine ⟨∑' i : ↑((s : Set ℕ)ᶜ), w (l i),∑' p, iterates l w p,?_,fun k => ⟨?_,?_⟩,fun k => ⟨?_,?_⟩⟩
  · rw [a.identity,←a.primitive.sum_add_tsum_compl (s:=s),sum_congr rfl fun i hi => by rw [e i hi],sum_const,n]
    norm_num
  · exact tsum_nonpos fun i => k _ (o _ i.property)
  · exact tsum_nonpos fun p => div_nonpos_of_nonpos_of_nonneg (k _ (h.multiple p)) (by positivity)
  · exact tsum_nonneg fun i => k _ (o _ i.property)
  · exact tsum_nonneg fun p => div_nonneg (k _ (h.multiple p)) (by positivity)

/-- The number of eigenvalues where the test is at least one. -/
theorem count_le {u w : ℝ → ℝ} {I c : ℝ} (a : Selberg lam l u w I) (h : ShortList l L) (nn : ∀ i, 0 ≤ lam i)
    (past : ∀ x, 5.2 ≤ x → w x ≤ 0) (near : w L ≤ c) (sign : ∀ x, 0 ≤ x → 0 ≤ u x) (t : Finset ℕ)
    (big : ∀ i ∈ t, 1 ≤ u (lam i)) : (t.card:ℝ) ≤ 21*c + I - u 0 := by
  obtain ⟨r,p,e,k,-⟩ := geometric_split a h
  obtain ⟨hr,hp⟩ := k past
  have m : (t.card:ℝ) ≤ ∑' i, u (lam i) := by
    refine le_trans ?_ (a.spectrum.sum_le_tsum t fun i _ => sign _ (nn i))
    have := card_nsmul_le_sum t (fun i => u (lam i)) 1 big
    simpa using this
  linarith

variable (f : StandardTrace lam l) (h : ShortList l L)
include f h

/-- Fewer than six eigenvalues up to 2.575. -/
theorem low_count (pos : ∀ i, 0 < lam i) (t : Finset ℕ) (ht : ∀ i ∈ t, lam i ≤ 2.575) : t.card < 6 := by
  have c := count_le (specializeTrace f.formula den_pos low_fourier) h (fun i => (pos i).le) (fun _ => low_past)
    (low_near h.low h.high) (fun _ => low_sign) t fun i hi => low_window (pos i) (ht i hi)
  have : (t.card:ℝ) < 6 := by linarith [low_int,low_zero]
  exact_mod_cast this

/-- Fewer than twelve eigenvalues from 2.575 to 5.5. -/
theorem middle_count (pos : ∀ i, 0 < lam i) (t : Finset ℕ) (ht : ∀ i ∈ t, 2.575 ≤ lam i ∧ lam i ≤ 5.5) : t.card < 12 := by
  have c := count_le (specializeTrace f.formula den_pos mid_fourier) h (fun i => (pos i).le) (fun _ => mid_past)
    (mid_near h.low h.high) (fun _ => mid_sign) t fun i hi => mid_window (ht i hi).1 (ht i hi).2
  have : (t.card:ℝ) < 12 := by linarith [mid_int,mid_zero]
  exact_mod_cast this
omit f h

/-! ### The first eigenvalue -/

theorem integral_linear (p q : Poly) (D : ℤ) : integral (plus p q) D = integral p D + integral q D := by
  rw [Quad.integral,Quad.integral,Quad.integral,←integral_add (tanh_integrable p D scale) (tanh_integrable q D scale)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [evalPlus]; ring
theorem integral_neg' (p : Poly) (D : ℤ) : integral (sc (-1) p) D = -integral p D := by
  rw [Quad.integral,Quad.integral,←integral_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [evalSc]; push_cast; ring
theorem integral_const (c D : ℤ) : integral [c] D = c/D*integral [1] 1 := by
  rw [Quad.integral,Quad.integral,←integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ev,Int.cast_one]; ring

/-- The hyperbolic tangent is at most one. -/
theorem integral_le_whole {p : Poly} {D : ℤ} (hD : 0 < D) (hp : ∀ x : ℝ, 0 < x → 0 ≤ ev p (x^2)) :
    integral p D ≤ whole p/D := by
  have g := Quad.gaussian p D
  rw [←g.2]
  refine setIntegral_mono_on (tanh_integrable p D scale) g.1 measurableSet_Ioi fun x hx => ?_
  have hx : 0 < x := hx
  refine mul_le_of_le_one_right (div_nonneg (mul_nonneg (mul_nonneg hx.le (hp x hx)) (exp_pos _).le) (by exact_mod_cast hD.le)) ?_
  rw [tanh_eq_sinh_div_cosh]
  exact (div_le_one (cosh_pos _)).mpr (sinh_lt_cosh _).le

theorem up_int : 16.1 ≤ integral upp Den := by
  have s : integral (plus [capc] (sc (-1) upp)) Den ≤ whole (plus [capc] (sc (-1) upp))/Den :=
    integral_le_whole den_pos fun x _ => pos (k:=12) (by decide +kernel) (sq_nonneg x)
  rw [integral_linear,integral_neg',integral_const] at s
  have w : (whole (plus [capc] (sc (-1) upp)):ℝ)/Den ≤ 9.8435 := by
    have : whole (plus [capc] (sc (-1) upp)) * 10000 ≤ 98435*Den := by decide +kernel
    have k : (whole (plus [capc] (sc (-1) upp)):ℝ) * 10000 ≤ 98435*Den := by exact_mod_cast this
    rw [div_le_iff₀ (by exact_mod_cast den_pos)]; linarith
  have c : (27.55:ℝ) ≤ capc/Den := by norm_num [capc,Den]
  nlinarith [constant_int]

theorem up_zero : spectral upp Den 0 ≤ 33.44 := by
  have e : exp (25/128) ≤ 1.21575 := by
    have := exp_bound' (x:=25/128) (by norm_num) (by norm_num) (n:=6) (by norm_num)
    refine this.trans ?_
    norm_num [sum_range_succ,Nat.factorial]
  have v : ev upp (25/16*(0-1/4))/Den ≤ 27.503 := by norm_num [upp,ev,Den]
  have r : spectral upp Den 0 = ev upp (25/16*(0-1/4))/Den*exp (25/128) := by
    rw [spectral,div_eq_mul_inv _ (exp _),←exp_neg]; norm_num
  rw [r]
  calc _ ≤ 27.503*exp (25/128) := mul_le_mul_of_nonneg_right v (exp_pos _).le
    _ ≤ _ := by linarith

include f h
/-- Not all eigenvalues exceed 2.7084. -/
theorem first_le : ∃ i, lam i < 2.7084 := by
  by_contra! n
  obtain ⟨r,p,e,-,k⟩ := geometric_split (specializeTrace f.formula den_pos up_fourier) h
  obtain ⟨hr,hp⟩ := k fun _ => up_past
  have t : (∑' i, spectral upp Den (lam i)) ≤ 0 := tsum_nonpos fun i => up_sign (n i)
  linarith [up_int,up_zero,up_near h.low h.high]

#print axioms low_count
#print axioms middle_count
#print axioms first_le
end
end Klein.Exact
