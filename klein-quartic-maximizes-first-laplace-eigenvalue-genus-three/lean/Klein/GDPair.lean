import LocalFrame
import BoxReference
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
/-! # A two-vector proof of the lower frame estimate

Take the variation vectors y = Dv and w = D(Jv). If y = Mα comes
from the twist-length formula, then |⟨α,w⟩| = 2c‖v‖². The identity
MᵀM = −M² on the second column suffices for the lower estimate,
without diagonalizing the full frame operator. -/
namespace Klein.Core
open Finset Darts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 66000

def gramEntry (j k n : ℕ) :=
  ((List.range n).map (fun i => cosineEntry i j * cosineEntry i k)).sum

private theorem gramCheck : (List.range 21).all (fun j => (List.range 21).all
    (fun k => gramEntry j k 21 == -coeff j k)) = true := by decide +kernel

theorem gram (j k : ℕ) (hj : j ∈ range 21) (hk : k ∈ range 21) :
    (∑ i ∈ range 21, (cosineEntry i j : ℝ)*(cosineEntry i k : ℝ)) = -(coeff j k : ℝ) := by
  have a (n : ℕ) : (∑ i ∈ range n, (cosineEntry i j : ℝ)*(cosineEntry i k : ℝ)) =
      (gramEntry j k n : ℝ) := by
    unfold gramEntry
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,List.range_succ,List.map_append,List.sum_append]
      simp
  have h := List.all_eq_true.mp (List.all_eq_true.mp gramCheck j
    (List.mem_range.mpr (mem_range.mp hj))) k (List.mem_range.mpr (mem_range.mp hk))
  simp only [beq_iff_eq] at h
  rw [a,h,Int.cast_neg]

def spin (v : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range 21, (cosineEntry i j : ℝ)*v j

theorem scalar {w : ℕ → ℝ} (v : ℕ → ℝ)
    (image : ∀ i ∈ range 21, w i = spin v i) (p : ℕ → ℝ) :
    (∑ i ∈ range 21, spin p i * spin w i) = 14*∑ j ∈ range 21, p j * w j := by
  have h (j : ℕ) (hj : j ∈ range 21) :
      (∑ i ∈ range 21, (cosineEntry i j : ℝ)*spin w i) = 14*w j := by
    unfold spin
    simp_rw [mul_sum]
    rw [sum_comm,← neg_neg (14*w j),← neg_mul,← imageEigen v w image j hj,← sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    simp_rw [← mul_assoc]
    rw [← sum_mul,gram j k hj hk,neg_mul]
  have r (i : ℕ) : spin p i * spin w i = ∑ j ∈ range 21, (cosineEntry i j : ℝ) * p j * spin w i := sum_mul _ _ _
  simp_rw [r]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [show 14*(p j*w j) = p j*(14*w j) by ring,← h j hj,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

def size (w : ℕ → ℝ) := ∑ i ∈ range 21, (w i)^2

open private Klein.Box.heptagon from BoxReference
open Real

/-- Simplified crossing cosine of the regular heptagon.
At d=L/8 this is cosh d/(1+cosh d). -/
def angleCos : ℝ := (1/2 + cos (2*π/7)) / (3/2 + cos (2*π/7))

theorem angleCos_lower : 0.529 ≤ angleCos := by
  have h := Klein.Box.heptagon.1
  unfold angleCos
  apply (le_div_iff₀ (by linarith only [h])).mpr
  linarith only [h]

structure Pair (t : ℝ) (y : ℕ → ℝ) where
  w : ℕ → ℝ
  alpha : ℕ → ℝ
  beta : ℕ → ℝ
  image : ∀ i ∈ range 21, y i = spin alpha i
  rotate : ∀ i ∈ range 21, w i = spin beta i
  pairing : (∑ i ∈ range 21, alpha i * w i)^2 = (2*angleCos*t^2)^2
  schur : size y + size w ≤ 21*2.601/6*t^2

namespace Pair
variable {t : ℝ} {y : ℕ → ℝ}

theorem product (a : Pair t y) : 56*angleCos^2*(t^2)^2 ≤ size y * size a.w := by
  have h := sum_mul_sq_le_sq_mul_sq (range 21) y (spin a.w)
  have norm : (∑ i ∈ range 21, (spin a.w i)^2) = 14*size a.w := by
    simp only [size,sq]
    exact scalar a.beta a.rotate a.w
  have eq : (∑ i ∈ range 21, y i * spin a.w i) = 14*∑ i ∈ range 21, a.alpha i*a.w i :=
    (sum_congr rfl (fun i hi => congrArg (· * spin a.w i) (a.image i hi))).trans
      (scalar a.beta a.rotate a.alpha)
  rw [norm,eq,mul_pow,a.pairing] at h
  change _ ≤ size y * _ at h
  linarith only [h]

/-- A one-coordinate witness for the scalar inequalities used by
LengthComparison. The coefficient is the Rayleigh quotient on v.
The trace parameter is a lower estimate for the true trace. -/
def witness (a : Pair t y) (ht : 0 < t) : FrameSpectrum t y := by
  let B := size y / t^2
  have tt := pow_pos ht 2
  have h : 0 < 56*angleCos^2*(t^2)^2 := by
    have k : 0 < angleCos := by linarith only [angleCos_lower]
    positivity
  have y0 : 0 < size y := pos_of_mul_pos_left (h.trans_le a.product)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have b : 0 < B := div_pos y0 tt
  have eq : B*t^2 = size y := div_mul_cancel₀ _ tt.ne'
  have p : 56*angleCos^2 / B * t^2 ≤ size a.w := by
    apply le_of_mul_le_mul_left _ y0
    rw [← eq]
    calc
      _ = 56*angleCos^2*(t^2)^2 := by field_simp; ring
      _ ≤ _ := by rw [eq]; exact a.product
  have up : B + 56*angleCos^2 / B ≤ 21*2.601/6 := by
    apply le_of_mul_le_mul_right _ tt
    rw [add_mul,eq]
    exact (add_le_add le_rfl p).trans a.schur
  refine {
    beta := fun _ => B
    component := fun i => if i = 0 then t else 0
    trace := 6*(B + 56*angleCos^2 / B)
    cosine := angleCos
    angle := angleCos_lower
    collar := by linarith only [up]
    nonneg := fun _ _ => b.le
    pair := fun _ _ => ?_
    coordinates := ?_
    lengths := ?_ }
  · field_simp
    ring
  · simp
  · change size y = _
    simp [eq]

#print axioms witness
end Pair
end
end Klein.Core
