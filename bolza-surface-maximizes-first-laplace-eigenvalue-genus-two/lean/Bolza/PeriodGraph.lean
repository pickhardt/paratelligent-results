import Period
import PeriodCoeff
import Mathlib.Tactic.FieldSimp

/-! Inverting the holomorphic block of the transported periods.
The rows are labelled 2 and 3, as in the original cohomology matrix.
Reversal of these rows and multiplication by unit phases leave the
sum of the four squared moduli unchanged. -/
namespace Bolza.PC
noncomputable section
set_option maxHeartbeats 1200000

variable {C : ℕ → ℕ → ℂ} {S : ℝ}

/-- Absolute entry errors of the transported frame from its value at the origin. -/
def Enclosed (C : ℕ → ℕ → ℂ) : Prop :=
  ∀ h j : ℕ, h < 4 → j < 2 → ‖C h j - (if h = j then 1 else 0)‖ ≤ (eps h j : ℝ)

def topDet (C : ℕ → ℕ → ℂ) := C 0 0 * C 1 1 - C 0 1 * C 1 0

private theorem diag_est {z : ℂ} {e : ℝ} (hz : ‖z-1‖ ≤ e) :
    1-e ≤ ‖z‖ ∧ ‖z‖ ≤ 1+e := by
  have a := abs_le.mp ((abs_norm_sub_norm_le z 1).trans hz)
  rw [norm_one] at a
  constructor <;> linarith only [a.1,a.2]

private structure Envelopes (C : ℕ → ℕ → ℂ) : Prop where
  a : 1-505029/1000000000 ≤ ‖C 0 0‖ ∧ ‖C 0 0‖ ≤ 1+505029/1000000000
  b : ‖C 0 1‖ ≤ 5208717/1000000000
  c : ‖C 1 0‖ ≤ 8098254/1000000000
  d : 1-175446/1000000000 ≤ ‖C 1 1‖ ∧ ‖C 1 1‖ ≤ 1+175446/1000000000
  e : ‖C 2 0‖ ≤ 5908722/1000000000
  f : ‖C 2 1‖ ≤ 8077661/1000000000
  g : ‖C 3 0‖ ≤ 26058323/1000000000
  k : ‖C 3 1‖ ≤ 17652797/1000000000

private theorem envelopes (hc : Enclosed C) : Envelopes C := by
  constructor
  · apply diag_est
    simpa [eps] using hc 0 0 (by decide) (by decide)
  · simpa [eps] using hc 0 1 (by decide) (by decide)
  · simpa [eps] using hc 1 0 (by decide) (by decide)
  · apply diag_est
    simpa [eps] using hc 1 1 (by decide) (by decide)
  · simpa [eps] using hc 2 0 (by decide) (by decide)
  · simpa [eps] using hc 2 1 (by decide) (by decide)
  · simpa [eps] using hc 3 0 (by decide) (by decide)
  · simpa [eps] using hc 3 1 (by decide) (by decide)

theorem det_lower (hc : Enclosed C) : 0.99927743 ≤ ‖topDet C‖ := by
  have a := envelopes hc
  have u := mul_le_mul a.a.1 a.d.1 (by norm_num) (norm_nonneg _)
  have v := mul_le_mul a.b a.c (norm_nonneg _) (by norm_num)
  have w := norm_sub_norm_le (C 0 0 * C 1 1) (C 0 1 * C 1 0)
  rw [norm_mul,norm_mul] at w
  exact le_trans (by linarith only [u,v]) w

theorem det_ne_zero (hc : Enclosed C) : topDet C ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (det_lower hc))

/-- The absolute cup pairing in the second row contains a factor of one third. -/
def rowScale (S : ℝ) (h : ℕ) := if h = 2 then S else 3*S

def graphEntry (C : ℕ → ℕ → ℂ) (S : ℝ) (h j : ℕ) : ℂ :=
  (if j = 0 then C h 0 * C 1 1 - C h 1 * C 1 0
   else C h 1 * C 0 0 - C h 0 * C 0 1) / ((rowScale S h : ℂ) * topDet C)

private theorem minor_bound {a b c d D : ℂ} {A B F G l u : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ F) (hd : ‖d‖ ≤ G)
    (hD : l ≤ ‖D‖) (hl : 0 < l) (hu : 0 < u)
    (check : A*B + F*G < u*l) : ‖(a*b-c*d)/D‖ < u := by
  rw [norm_div, div_lt_iff₀ (hl.trans_le hD)]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  rw [norm_mul,norm_mul]
  refine lt_of_le_of_lt (add_le_add
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg _).trans hc))) ?_
  exact check.trans_le (mul_le_mul_of_nonneg_left hD hu.le)

private theorem scale_lo (hc : Enclosed C) (hs : 1.42812 ≤ S) :
    1.42708808 ≤ ‖(rowScale S 2 : ℂ) * topDet C‖ ∧
    3*1.42708808 ≤ ‖(rowScale S 3 : ℂ) * topDet C‖ := by
  have u := mul_le_mul hs (det_lower hc) (by norm_num) (by linarith only [hs])
  have t : 0 ≤ S := by linarith only [hs]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,rowScale,if_true,
    if_neg (by decide : (3:ℕ) ≠ 2),abs_of_nonneg t,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  constructor <;> linarith only [u]

theorem graph_caps (hc : Enclosed C) (hs : 1.42812 ≤ S) :
    ‖graphEntry C S 2 0‖ < 0.004187 ∧ ‖graphEntry C S 2 1‖ < 0.005685 ∧
    ‖graphEntry C S 3 0‖ < 0.006122 ∧ ‖graphEntry C S 3 1‖ < 0.004158 := by
  have a := envelopes hc
  obtain ⟨u,v⟩ := scale_lo hc hs
  exact ⟨minor_bound a.e a.d.2 a.f a.c u (by norm_num) (by norm_num) (by norm_num),
    minor_bound a.f a.a.2 a.e a.b u (by norm_num) (by norm_num) (by norm_num),
    minor_bound a.g a.d.2 a.k a.c v (by norm_num) (by norm_num) (by norm_num),
    minor_bound a.k a.a.2 a.g a.b v (by norm_num) (by norm_num) (by norm_num)⟩

theorem graph_target (hc : Enclosed C) (hs : 1.42812 ≤ S) :
    ‖graphEntry C S 2 0‖^2 + ‖graphEntry C S 2 1‖^2 +
    ‖graphEntry C S 3 0‖^2 + ‖graphEntry C S 3 1‖^2 ≤ graphTarget := by
  obtain ⟨a,b,c,d⟩ := graph_caps hc hs
  exact add_le_add (add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) a.le _)
    (pow_le_pow_left₀ (norm_nonneg _) b.le _)) (pow_le_pow_left₀ (norm_nonneg _) c.le _))
    (pow_le_pow_left₀ (norm_nonneg _) d.le _)


/-- The row-reversed, phase-adjusted coordinates are normalized by the
two cup pairings. These equations specify the image of the holomorphic
block without introducing an inverse as an extra hypothesis. -/
def GraphEquations (C : ℕ → ℕ → ℂ) (S : ℝ) (Z : ℕ → ℕ → ℂ) : Prop :=
  ∀ h ∈ ({2,3} : Finset ℕ), ∀ j < 2,
    (rowScale S h : ℂ) * (Z h 0 * C 0 j + Z h 1 * C 1 j) = C h j

private theorem denom_ne (hc : Enclosed C) (hs : 1.42812 ≤ S) (h : ℕ) :
    (rowScale S h : ℂ) * topDet C ≠ 0 := by
  have t : 0 < rowScale S h := by
    unfold rowScale
    split <;> linarith only [hs]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr t.ne') (det_ne_zero hc)

theorem graph_equations (hc : Enclosed C) (hs : 1.42812 ≤ S) :
    GraphEquations C S (graphEntry C S) := by
  intro h _ j hj
  have w := denom_ne hc hs h
  simp only [graphEntry,if_true,if_neg (by decide : (1:ℕ) ≠ 0)]
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div, ← add_div, ← mul_div_assoc, div_eq_iff w]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> unfold topDet <;> ring

variable {Z : ℕ → ℕ → ℂ}
theorem graphEquation_unique (hc : Enclosed C) (hs : 1.42812 ≤ S)
    (he : GraphEquations C S Z) {h : ℕ} (hh : h ∈ ({2,3} : Finset ℕ)) {j : ℕ}
    (hj : j < 2) : Z h j = graphEntry C S h j := by
  have a := he h hh 0 (by decide)
  have b := he h hh 1 (by decide)
  unfold graphEntry
  rw [eq_div_iff (denom_ne hc hs h), ← a, ← b]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;>
    simp only [if_true, if_neg (by decide : (1:ℕ) ≠ 0),topDet] <;> ring

theorem graph_target_of_equations (hc : Enclosed C) (hs : 1.42812 ≤ S)
    (he : GraphEquations C S Z) :
    ‖Z 2 0‖^2 + ‖Z 2 1‖^2 + ‖Z 3 0‖^2 + ‖Z 3 1‖^2 ≤ graphTarget := by
  have hr (h j : ℕ) (hh : h ∈ ({2,3} : Finset ℕ)) (hj : j < 2) :=
    graphEquation_unique hc hs he hh hj
  rw [hr 2 0 (by decide) (by decide), hr 2 1 (by decide) (by decide),
      hr 3 0 (by decide) (by decide), hr 3 1 (by decide) (by decide)]
  exact graph_target hc hs

#print axioms det_lower
#print axioms graph_target
#print axioms graph_equations
#print axioms graph_target_of_equations
end
end Bolza.PC
