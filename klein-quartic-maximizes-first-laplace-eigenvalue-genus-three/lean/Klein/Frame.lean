import MatrixRows
namespace Klein
open Finset
set_option maxHeartbeats 1500000

theorem scaleSum (c : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, c*y i) = c * ∑ i ∈ range n, y i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih, mul_add]

/-- q has weight two at the eight positive entries of the squared
cosine matrix, one at its eight zeros, and zero elsewhere. -/
structure Frame (t : ℝ) (len : ℕ → ℝ) (L : ℝ) where
  y : ℕ → ℝ
  r : ℕ → ℝ
  eigen : ∀ j ∈ range 21, (∑ i ∈ range 21, (Darts.coeff j i : ℝ)*y i) = -14*y j
  lower : 2.30*t^2 ≤ ∑ i ∈ range 21, (y i)^2
  length : ∀ i ∈ range 21, len i ≤ L + y i + r i
  pos : ∀ i ∈ range 21, 0 ≤ r i
  each : ∀ i ∈ range 21, r i ≤ 0.941*t^2
  total : (∑ i ∈ range 21, r i) ≤ 4.221*t^2

variable {t L d : ℝ} {len : ℕ → ℝ}
/-- The column sums are checked on the same table as the row weights. -/
def columnCheck (i : ℕ) : Bool :=
  ((List.range 21).map (fun j => Darts.coeff j i)).sum == (0 : ℤ)

theorem columnsChecked : (List.range 21).all columnCheck = true := by decide +kernel

theorem columnReal (i n : ℕ) :
    (∑ j ∈ range n, (Darts.coeff j i : ℝ)) =
      (((List.range n).map (fun j => Darts.coeff j i)).sum : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

theorem Frame.zero (a : Frame t len L) : (∑ i ∈ range 21, a.y i) = 0 := by
  have e := sum_congr (show range 21 = range 21 from rfl) a.eigen
  rw [sum_comm,scaleSum] at e
  have z : (∑ i ∈ range 21, ∑ j ∈ range 21, (Darts.coeff j i : ℝ)*a.y i) = 0 := by
    apply sum_eq_zero
    intro i hi
    have h := List.all_eq_true.mp columnsChecked i (List.mem_range.mpr (mem_range.mp hi))
    simp only [columnCheck,beq_iff_eq] at h
    simp_rw [mul_comm _ (a.y i)]
    rw [scaleSum,columnReal,h]
    simp
  linarith only [e,z]

theorem Frame.row (a : Frame t len L) (j : ℕ) (hj : j ∈ range 21) :
    (∑ i ∈ range 21, Darts.q j i * a.y i) = -4*a.y j := by
  have e : 2*(∑ i ∈ range 21, Darts.q j i * a.y i) =
      ∑ i ∈ range 21, ((Darts.coeff j i : ℝ)*a.y i + 2*a.y i +
        if j = i then 6*a.y i else 0) := by
    rw [← scaleSum]
    apply sum_congr rfl
    intro i hi
    by_cases h : j = i <;> simp [Darts.q,Darts.twice,h] <;> ring
  rw [sum_add_distrib,sum_add_distrib,a.eigen j hj,scaleSum,a.zero] at e
  rw [sum_eq_single_of_mem j hj (f := fun i => if j = i then 6*a.y i else 0)
    (fun i _ hi => if_neg (Ne.symm hi)),if_pos rfl] at e
  linarith

theorem frameBound (a : Frame t len L) (hd : 0 ≤ d)
    (floorLen : ∀ i ∈ range 21, L-d ≤ len i) :
    2.30*t^2 ≤ (6*d+4.221*t^2/2)*(21*d+4.221*t^2) + 4.221*t^2*(d+0.941*t^2) := by
  have lo : ∀ i ∈ range 21, 0 ≤ a.y i + d + a.r i := by
    intro i hi
    linarith only [floorLen i hi,a.length i hi]
  let U := 6*d+4.221*t^2/2
  let V := d+0.941*t^2
  have hiY : ∀ j ∈ range 21, a.y j ≤ U := by
    intro j hj
    have s : (∑ i ∈ range 21, (-d*Darts.q j i - 2*a.r i)) ≤
        ∑ i ∈ range 21, Darts.q j i*a.y i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨p,b⟩ := Darts.weights j hj i hi
      linarith only [mul_nonneg p (lo i hi), mul_le_mul_of_nonneg_right b (a.pos i hi)]
    rw [sum_sub_distrib,scaleSum,scaleSum,a.row j hj,Darts.rowSum j hj] at s
    unfold U
    linarith only [s,a.total]
  have h : (∑ i ∈ range 21, (a.y i)^2) ≤
      ∑ i ∈ range 21, (U*(a.y i+d+a.r i)+V*a.r i-d*a.y i) := by
    apply sum_le_sum
    intro i hi
    have hV : -a.y i ≤ V := by unfold V; linarith only [lo i hi,a.each i hi]
    linarith only [mul_le_mul_of_nonneg_right (hiY i hi) (lo i hi),
      mul_le_mul_of_nonneg_right hV (a.pos i hi)]
  rw [sum_sub_distrib,sum_add_distrib,scaleSum,scaleSum,scaleSum,
      sum_add_distrib,sum_add_distrib,a.zero,sum_const,card_range,nsmul_eq_mul] at h
  have u : 0 ≤ U := by unfold U; nlinarith [sq_nonneg t]
  have v : 0 ≤ V := by unfold V; nlinarith [sq_nonneg t]
  have h1 := mul_le_mul_of_nonneg_left a.total u
  have h2 := mul_le_mul_of_nonneg_left a.total v
  simp only [U,V] at h h1 h2
  norm_num at h
  linarith only [h,h1,h2,a.lower]

theorem innerSphere (a : Frame 0.14 len L) :
    ∃ i ∈ range 21, len i < L-0.012 := by
  by_contra! h
  have bad := frameBound a (by norm_num : (0:ℝ) ≤ 0.012) h
  norm_num at bad

#print axioms Frame.zero
#print axioms innerSphere

theorem sphere (a : Frame 0.20 len L) :
    ∃ i ∈ range 21, len i < L-0.0147 := by
  by_contra! h
  have bad := frameBound a (by norm_num : (0:ℝ) ≤ 0.0147) h
  norm_num at bad

/-- The sharper sphere coefficients, if available throughout the smaller
ball, also eliminate the entire required annulus with one quadratic. -/
theorem annulus (a : Frame t len L) (ht : 0.065 ≤ t) (hu : t ≤ 0.20)
    (gap : L-0.006627 ≤ 3.92932) (sys : ∀ i ∈ range 21, 3.92932 < len i) : False := by
  have h := frameBound a (by norm_num : (0:ℝ) ≤ 0.006627)
    (fun i hi => gap.trans (sys i hi).le)
  have lo : 0.065^2 ≤ t^2 := by nlinarith
  have up : t^2 ≤ 0.20^2 := by nlinarith
  have chord := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr up)
  linarith only [h,lo,up,chord]

#print axioms frameBound
#print axioms sphere
#print axioms annulus
end Klein
