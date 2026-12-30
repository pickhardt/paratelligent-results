import BoxTaylor

/-! Necessary affine inequalities in the unshifted twelve real coordinates. -/
namespace Klein.Box
open Real Finset
set_option maxHeartbeats 2200000
noncomputable section

abbrev Point := Fin 12 → ℝ
def dot (a x : Point) := ∑ i, a i*x i
def support (a r : Point) := ∑ i, |a i| *r i
def combineRows (n : ℕ) (w : ℕ → ℝ) (a : ℕ → Point) : Point :=
  fun j => ∑ i ∈ range n, w i * a i j

theorem dot_combine (n : ℕ) (w : ℕ → ℝ) (a : ℕ → Point) (x : Point) :
    dot (combineRows n w a) x = ∑ i ∈ range n, w i * dot (a i) x := by
  simp only [dot,combineRows,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem support_bound (a : Point) {x r : Point} (h : ∀ i, |x i| ≤ r i) :
    |dot a x| ≤ support a r := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

structure Row where
  a : Point
  b : ℝ

def Row.holds (q : Row) (x : Point) := dot q.a x ≤ q.b

/-- A trace on one segment. All terms, including the half-trace normalization,
are exponentials. Directions are the gradients at the center. -/
structure Trace (x : Point) where
  n : ℕ
  ne : 0 < n
  term : ℕ → Exponent
  v : ℕ → Point
  derivative : ∀ i ∈ range n, (term i).jet.g 0 = dot (v i) x

namespace Trace
variable {x : Point} (t : Trace x)
def z (i : ℕ) := exp ((t.term i).jet.f 0)
def start := ∑ i ∈ range t.n, t.z i
def finish := ∑ i ∈ range t.n, exp ((t.term i).jet.f 1)

theorem start_pos : 0 < t.start :=
  sum_pos (fun _ _ => exp_pos _) ⟨0,mem_range.mpr t.ne⟩
theorem finish_pos : 0 < t.finish :=
  sum_pos (fun _ _ => exp_pos _) ⟨0,mem_range.mpr t.ne⟩

/-- The upper row is multiplied through by the positive value at the center. -/
def upper (U : ℝ) : Row :=
  ⟨combineRows t.n t.z t.v, t.start*log (U/t.start)⟩

theorem upper_valid {U : ℝ} (hu : t.finish ≤ U) : (t.upper U).holds x := by
  let a := log (U/t.start)
  have eq : exp a * t.start = U := by
    rw [exp_log (div_pos (t.finish_pos.trans_le hu) t.start_pos),div_mul_cancel₀ _ t.start_pos.ne']
  have h : (∑ i ∈ range t.n, exp a * (t.z i * dot (t.v i) x - t.z i*a + t.z i)) ≤
      t.finish := by
    apply sum_le_sum
    intro i hi
    have d := (taylor (t.term i).bound).1
    rw [t.derivative i hi] at d
    calc
      _ = t.z i * exp a * (dot (t.v i) x - a + 1) := by ring
      _ ≤ t.z i * exp a * exp (dot (t.v i) x - a) :=
        mul_le_mul_of_nonneg_left (add_one_le_exp _) (mul_nonneg (exp_pos _).le (exp_pos _).le)
      _ ≤ _ := by
        unfold z
        rw [← exp_add,← exp_add,exp_le_exp]
        linarith only [d]
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,← sum_mul] at h
  change dot (combineRows t.n t.z t.v) x ≤ t.start*a
  rw [dot_combine]
  apply le_of_mul_le_mul_left _ (exp_pos a)
  unfold start at eq ⊢
  linarith only [eq,h,hu]

def scale (i : ℕ) := t.z i * exp (t.term i).error
def spread (r : Point) (i : ℕ) := support (t.v i) r

/-- Subtract the secant's linear part. Not dividing by the positive
constant term only changes the dual multiplier. -/
def lower (L : ℝ) (r : Point) : Row :=
  ⟨combineRows t.n (fun i => -(t.scale i * (sinh (t.spread r i) / t.spread r i))) t.v,
    (∑ i ∈ range t.n, t.scale i * cosh (t.spread r i)) - L⟩

theorem lower_valid {L : ℝ} {r : Point} (hr : ∀ i, |x i| ≤ r i) (hl : L ≤ t.finish) :
    (t.lower L r).holds x := by
  have h : t.finish ≤ ∑ i ∈ range t.n,
      (t.scale i * cosh (t.spread r i) -
        -(t.scale i * (sinh (t.spread r i) / t.spread r i)) * dot (t.v i) x) := by
    apply sum_le_sum
    intro i hi
    have d := (taylor (t.term i).bound).2
    rw [t.derivative i hi] at d
    have b : |dot (t.v i) x| ≤ t.spread r i := support_bound _ hr
    calc
      _ ≤ exp ((t.term i).jet.f 0 + dot (t.v i) x + (t.term i).error) := exp_le_exp.mpr d
      _ = t.scale i * exp (dot (t.v i) x) := by rw [exp_add,exp_add]; unfold scale z; ring
      _ ≤ _ := by
        apply le_trans (mul_le_mul_of_nonneg_left (secant b)
          (show 0 ≤ t.scale i from mul_nonneg (exp_pos _).le (exp_pos _).le))
        exact le_of_eq (by ring)
  rw [sum_sub_distrib] at h
  simp only [Row.holds,lower,dot_combine]
  linarith only [h,hl]
end Trace

#print axioms Trace.upper_valid
#print axioms Trace.lower_valid
end
end Klein.Box
