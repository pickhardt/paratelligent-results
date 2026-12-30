import RadialTails
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.SmoothSeries

/-! From bivariate Taylor coefficients to an estimate on an entire disk.
We group terms by total degree. The first 56 diagonals lie in the
56 by 56 square tested by the interval calculation. -/
namespace Bolza.Radial.Mirror
noncomputable section
open Finset
set_option maxHeartbeats 2000000

abbrev Matrix := ℕ → ℕ → ℂ

def diagonal (f : ℕ → ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (n+1), f j (n-j)

def square (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ range 56, ∑ k ∈ range 56, g j k

private theorem triangle (g : ℕ → ℕ → ℝ) (n : ℕ) :
    (∑ d ∈ range n, ∑ j ∈ range (d+1), g j (d-j)) =
    ∑ j ∈ range n, ∑ k ∈ range (n-j), g j k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun j => g j (n-j)),
      sum_range_succ (fun j => ∑ k ∈ range (n+1-j), g j k),← add_assoc,← sum_add_distrib]
    congr 1
    · apply sum_congr rfl
      intro j hj
      have h := mem_range.mp hj
      rw [show n+1-j = (n-j)+1 by omega,sum_range_succ]
    · simp

private theorem finite {f : Matrix} {g : ℕ → ℕ → ℝ} (h : ∀ j k, ‖f j k‖ ≤ g j k) :
    ‖∑ n ∈ range 56, diagonal f n‖ ≤ square g := by
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ n ∈ range 56, ∑ j ∈ range (n+1), g j (n-j))
  · exact sum_le_sum fun n _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => h _ _)
  rw [triangle]
  exact sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.sub_le _ _)) (fun n _ _ => (norm_nonneg _).trans (h _ n))

def Bound (a : Matrix) : Prop :=
  ∀ j k, ‖a j k‖ ≤ 10^6 * (100/65:ℝ)^(j+k)

def valWeight (a : Matrix) (r : ℝ) (j k : ℕ) := ‖a j k‖ * r^(j+k)
def gradWeight (a : Matrix) (r : ℝ) (j k : ℕ) :=
  ((j:ℝ)+k) * ‖a j k‖ * r^(j+k-1)

def major (n : ℕ) : ℝ :=
  10^6 * (n:ℝ) * (18/65)^n / (18/100)

theorem Bound.grad {a : Matrix} (h : Bound a) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 18/100)
    (j k : ℕ) : gradWeight a r j k ≤ major (j+k) := by
  have p : 0 ≤ (j:ℝ)+k := by positivity
  have b := mul_le_mul (mul_le_mul_of_nonneg_left (h j k) p)
    (pow_le_pow_left₀ hr hu (j+k-1)) (by positivity) (by positivity)
  apply b.trans
  unfold major
  rw [← show ((j+k:ℕ):ℝ) = j+k by push_cast; rfl]
  generalize j+k = n
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Nat.succ_sub_one,pow_succ,pow_succ,
      show (18/65:ℝ) = 100/65 * (18/100) by norm_num,mul_pow]
    exact le_of_eq (by ring)

theorem Bound.val {a : Matrix} (h : Bound a) {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 18/100)
    (j k : ℕ) (hp : 1 ≤ j+k) : valWeight a r j k ≤ major (j+k) := by
  apply le_trans _ (h.grad hr hu j k)
  have q : (j:ℝ)+k ≥ 1 := by exact_mod_cast hp
  unfold valWeight gradWeight
  have e : r^(j+k) = r^(j+k-1)*r := by rw [← pow_succ,Nat.sub_add_cancel hp]
  rw [e,← mul_assoc,mul_right_comm ((j:ℝ)+k),mul_comm ((j:ℝ)+k)]
  linarith only [mul_le_mul_of_nonneg_left (show r ≤ (j:ℝ)+k by linarith)
    (show 0 ≤ ‖a j k‖ * r^(j+k-1) by positivity)]

theorem bound_diagonal {f : Matrix} {n : ℕ}
    (h : ∀ j k, j+k = n → ‖f j k‖ ≤ major n) :
    ‖diagonal f n‖ ≤ ((n:ℝ)+1)*major n := by
  apply (norm_sum_le _ _).trans
  have e := sum_le_sum (s := range (n+1)) (f:=fun j => ‖f j (n-j)‖)
    (g:=fun _ => major n) (fun j hj => h j (n-j) (by have := mem_range.mp hj; omega))
  simpa using e

theorem major_cost (k : ℕ) : (((k+56:ℕ):ℝ)+1)*major (k+56) = cost k := by
  unfold cost major
  push_cast
  ring

theorem major_summable : Summable fun n : ℕ => ((n:ℝ)+1)*major n := by
  apply (summable_nat_add_iff 56).mp
  exact tail.1.congr fun k => (major_cost k).symm

theorem evaluate {f : Matrix} {g : ℕ → ℕ → ℝ}
    (h : ∀ j k, ‖f j k‖ ≤ g j k)
    (hm : ∀ j k, 1 ≤ j+k → g j k ≤ major (j+k)) :
    Summable (diagonal f) ∧ ‖∑' n, diagonal f n‖ ≤ square g + 1/10^18 := by
  have e (n : ℕ) : ‖diagonal f (n+56)‖ ≤ cost n := by
    rw [← major_cost]
    apply bound_diagonal
    intro j k hj
    rw [← hj]
    exact (h j k).trans (hm j k (by omega))
  have s : Summable fun n => diagonal f (n+56) := Summable.of_norm_bounded _ tail.1 e
  have s₀ := (summable_nat_add_iff 56).mp s
  refine ⟨s₀,?_⟩
  rw [← s₀.sum_add_tsum_nat_add 56]
  apply (norm_add_le _ _).trans
  apply add_le_add (finite h)
  exact (norm_tsum_le_tsum_norm s.norm).trans
    ((s.norm.tsum_le_tsum e tail.1).trans tail.2.le)

def term (a : Matrix) (v w : ℂ) (j k : ℕ) := a j k * v^j * w^k

def series (a : Matrix) (v w : ℂ) := ∑' n, diagonal (term a v w) n

theorem term_norm {a : Matrix} {r : ℝ} {v w : ℂ} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r)
    (j k : ℕ) : ‖term a v w j k‖ ≤ valWeight a r j k := by
  unfold term valWeight
  rw [norm_mul,norm_mul,norm_pow,norm_pow,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv j)
       (pow_le_pow_left₀ (norm_nonneg _) hw k) (by positivity)
       (pow_nonneg ((norm_nonneg _).trans hv) _)) (norm_nonneg _)

theorem value {a : Matrix} (ha : Bound a) {r : ℝ} (hu : r ≤ 18/100)
    {v w : ℂ} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) :
    Summable (diagonal (term a v w)) ∧
      ‖series a v w‖ ≤ square (valWeight a r) + 1/10^18 :=
  evaluate (term_norm hv hw) (ha.val ((norm_nonneg _).trans hv) hu)

#print axioms value
end
end Bolza.Radial.Mirror

/-! Absolute control of differentiated diagonal series. Complexifying
the line parameter allows simultaneous changes in both arguments, in
particular the paired directions u and its conjugate. -/
namespace Bolza.Radial.Mirror
noncomputable section
open Finset Metric
set_option maxHeartbeats 2400000

def delta (j k : ℕ) (v w u : ℂ) := (j:ℂ) * v^(j-1) * u * w^k

def differential (a : Matrix) (v w u t : ℂ) (j k : ℕ) :=
  a j k * (delta j k v w u + delta k j w v t)

private theorem delta_norm {r : ℝ} {v w u : ℂ} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r)
    (hu : ‖u‖ ≤ 1) (j k : ℕ) :
    ‖delta j k v w u‖ ≤ j * r^(j+k-1) := by
  cases j with
  | zero => simp [delta]
  | succ j =>
    simp only [delta,norm_mul,norm_pow,Complex.norm_natCast,Nat.succ_sub_one,
      show j+1+k-1 = j+k by omega,pow_add]
    have hr := (norm_nonneg _).trans hv
    calc
      _ ≤ (↑(j+1:ℕ):ℝ) * r^j * 1 * r^k := by
        gcongr
      _ = _ := by ring

theorem differential_norm {a : Matrix} {r : ℝ} {v w u t : ℂ}
    (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) (hu : ‖u‖ ≤ 1) (ht : ‖t‖ ≤ 1)
    (j k : ℕ) : ‖differential a v w u t j k‖ ≤ gradWeight a r j k := by
  unfold differential gradWeight
  rw [norm_mul]
  have d := (norm_add_le _ _).trans (add_le_add (delta_norm hv hw hu j k) (delta_norm hw hv ht k j))
  rw [Nat.add_comm k j] at d
  exact (mul_le_mul_of_nonneg_left d (norm_nonneg _)).trans_eq (by ring)

private theorem diff_term (a : Matrix) (v w u t z : ℂ) (j k : ℕ) :
    HasDerivAt (fun s => term a (v+s*u) (w+s*t) j k)
      (differential a (v+z*u) (w+z*t) u t j k) z := by
  have l : HasDerivAt (fun s => v+s*u) u z := by
    simpa using (((hasDerivAt_id' z).mul_const u).const_add v)
  have r : HasDerivAt (fun s => w+s*t) t z := by
    simpa using (((hasDerivAt_id' z).mul_const t).const_add w)
  convert (((l.pow j).const_mul (a j k)).mul (r.pow k)) using 1
  unfold differential delta
  ring

private theorem diff_diag (a : Matrix) (v w u t z : ℂ) (n : ℕ) :
    HasDerivAt (fun s => diagonal (term a (v+s*u) (w+s*t)) n)
      (diagonal (differential a (v+z*u) (w+z*t) u t) n) z := by
  exact HasDerivAt.sum (A:=fun j s => term a (v+s*u) (w+s*t) j (n-j))
    (A':=fun j => differential a (v+z*u) (w+z*t) u t j (n-j))
    (fun j _ => diff_term a v w u t z j (n-j))

theorem derivative {a : Matrix} (ha : Bound a) {r : ℝ} (hr : r < 18/100)
    {v w u t : ℂ} (hv : ‖v‖ ≤ r) (hw : ‖w‖ ≤ r) (hu : ‖u‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    HasDerivAt (fun s : ℂ => series a (v+s*u) (w+s*t))
      (∑' n, diagonal (differential a v w u t) n) 0 ∧
    ‖∑' n, diagonal (differential a v w u t) n‖ ≤ square (gradWeight a r) + 1/10^18 := by
  have d := differential_norm (a:=a) hv hw hu ht
  refine ⟨?_, (evaluate d (fun j k _ => ha.grad ((norm_nonneg _).trans hv) hr.le j k)).2⟩
  let s := ball (0:ℂ) (18/100-r)
  let f (n : ℕ) (z : ℂ) := diagonal (term a (v+z*u) (w+z*t)) n
  let g (n : ℕ) (z : ℂ) := diagonal (differential a (v+z*u) (w+z*t) u t) n
  have hb : (0:ℂ) ∈ s := mem_ball_self (sub_pos.mpr hr)
  have ib : IsPreconnected s := (convex_ball (0:ℂ) (18/100-r)).isPreconnected
  have h0 : Summable fun n => f n 0 := by simpa [f] using (value ha hr.le hv hw).1
  have e (n : ℕ) (z : ℂ) (hz : z ∈ s) : ‖g n z‖ ≤ ((n:ℝ)+1)*major n := by
    have hz' : ‖z‖ < 18/100-r := by simpa only [s,mem_ball,dist_zero_right] using hz
    have b (y p : ℂ) (hy : ‖y‖ ≤ r) (hp : ‖p‖ ≤ 1) : ‖y+z*p‖ ≤ 18/100 := by
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      linarith only [hy,hz',mul_le_mul_of_nonneg_left hp (norm_nonneg z)]
    apply bound_diagonal
    intro j k hj
    rw [← hj]
    exact (differential_norm (b v u hv hu) (b w t hw ht) hu ht j k).trans
      (ha.grad (by norm_num) le_rfl j k)
  have m := hasDerivAt_tsum_of_isPreconnected (g:=f) (g':=g) major_summable
    (show IsOpen s from isOpen_ball) ib (fun n z _ => diff_diag a v w u t z n) e hb h0 hb
  simpa only [g,f,series,zero_mul,add_zero] using m

#print axioms derivative
end
end Bolza.Radial.Mirror
