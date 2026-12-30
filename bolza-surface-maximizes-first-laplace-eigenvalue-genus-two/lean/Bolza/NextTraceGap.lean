import NextTraceBase

/-! # The trace gap from the compact embedding

A nonconstant coefficient of the real diagonal entry forces its first
embedding outside the open trace interval. In the remaining case parity
forces the entry to be ±1, saturating the norm bound at the compact place.
The other three real coordinates then vanish in both embeddings. -/

namespace Bolza.Quasi.Mirrors.Oct
set_option maxHeartbeats 1800000

private theorem root_range : 1 < root ∧ root < 2 := by
  unfold root
  constructor <;> nlinarith only [Real.sqrt_nonneg 2,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- If m = n√2, replacing (m,n) by (2n-m,m-n) decreases |n|. -/
private theorem no_ratio (D : ℕ) (m n : ℤ) (bound : n.natAbs ≤ D)
    (e : (m:ℝ) = n*root) : m = 0 ∧ n = 0 := by
  by_cases zero : n = 0
  · subst n
    simpa using e
  have short : |m-n| < |n| := by
    have t : |((m-n : ℤ):ℝ)| < |(n:ℝ)| := by
      rw [Int.cast_sub,e,← mul_sub_one,abs_mul,abs_of_pos (sub_pos.mpr root_range.1)]
      exact mul_lt_of_lt_one_right (abs_pos.mpr (by exact_mod_cast zero))
        (by linarith only [root_range.2])
    exact_mod_cast t
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at short
  have rel : ((2*n-m : ℤ):ℝ) = ((m-n : ℤ):ℝ)*root := by
    push_cast
    rw [e]
    have q : root^2 = 2 := Real.sq_sqrt (by norm_num)
    linear_combination -(n:ℝ) * q
  cases D with
  | zero => omega
  | succ D =>
    have w := no_ratio D (2*n-m) (m-n) (by omega) rel
    omega
termination_by D

theorem Quad.vanish {x y : ℝ} {r : ℤ} (h : Quad x y r) (hy : y = 0) : x = 0 := by
  obtain ⟨m,n,hx,e,_⟩ := h
  obtain ⟨rfl,rfl⟩ := no_ratio n.natAbs m n le_rfl (sub_eq_zero.mp (e.symm.trans hy))
  simpa using hx

private theorem diag_gap {x y : ℝ} (h : Quad x y 1) (hy : |y| ≤ 1)
    (hx : |x| < 1+root) : (x = 1 ∨ x = -1) ∧ y = x := by
  obtain ⟨m,n,rfl,rfl,odd⟩ := h
  obtain ⟨lo,up⟩ := abs_le.mp hy
  obtain ⟨l,u⟩ := abs_lt.mp hx
  have zero : n = 0 := by
    rcases lt_trichotomy n 0 with neg|eq|pos
    · have b : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have c := mul_le_mul_of_nonneg_right b (zero_lt_one.trans root_range.1).le
      have d : (m:ℝ) < 0 := by linarith only [c,up,root_range.1]
      have f : m < 0 := by exact_mod_cast d
      have g : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      linarith only [g,c,l]
    · exact eq
    · have b : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have c := mul_le_mul_of_nonneg_right b (zero_lt_one.trans root_range.1).le
      have d : 0 < (m:ℝ) := by linarith only [c,lo,root_range.1]
      have f : 0 < m := by exact_mod_cast d
      have g : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      linarith only [g,c,u]
  subst n
  simp only [Int.cast_zero,zero_mul,sub_zero,add_zero] at lo up ⊢
  have a : -1 ≤ m := by exact_mod_cast lo
  have b : m ≤ 1 := by exact_mod_cast up
  refine ⟨?_,trivial⟩
  rcases (show m = 1 ∨ m = -1 by omega) with rfl|rfl <;> norm_num

theorem trace_gap {a b a' b' : ℂ} (h : Admissible a b a' b') :
    (b = 0 ∧ (a = 1 ∨ a = -1)) ∨ 1 + root ≤ |a.re| := by
  rcases le_or_gt (1+root) |a.re| with big|small
  · exact Or.inr big
  left
  have alt := h.alt
  unfold unimod at alt
  rw [Complex.sq_norm,Complex.normSq_apply] at alt
  have p : 0 < root+1 := by linarith only [root_range.1]
  have q := mul_nonneg p.le (sq_nonneg ‖b'‖)
  have r : |a'.re| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs]
    nlinarith only [q,alt,sq_nonneg a'.im]
  obtain ⟨sign,t⟩ := diag_gap h.diag.1 r small
  have s : a'.re * a'.re = 1 := by rw [t]; rcases sign with u|u <;> rw [u] <;> norm_num
  have im : a'.im = 0 := by nlinarith only [q,alt,s]
  have off : b' = 0 := by
    have v : (root+1) * ‖b'‖^2 = 0 := by rw [im] at alt; linarith only [s,alt]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp v).resolve_left p.ne'))
  obtain ⟨_,w⟩ := h.off
  have y := h.diag.2.vanish im
  refine ⟨Complex.ext (w.1.vanish (by rw [off]; rfl)) (w.2.vanish (by rw [off]; rfl)),?_⟩
  rcases sign with u|u
  · exact Or.inl (Complex.ext u y)
  · exact Or.inr (Complex.ext (by simpa using u) (by simpa using y))

#print axioms Quad.vanish
#print axioms trace_gap
end Bolza.Quasi.Mirrors.Oct
