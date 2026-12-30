import HBColumn
/-! # Euclidean jets of monomials in z and its conjugate

A jet contains the two first derivatives and the four ordered second
derivatives in Cartesian coordinates. Multiplication by either linear
factor obeys the product rule. Keeping an explicit degree bound avoids
a division by the coordinate at the center of the disk. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles
open Column
open scoped ComplexConjugate
structure Jet where
  value : ℂ
  first : Bool → ℂ
  second : Bool → Bool → ℂ

namespace Jet

def start : Jet := ⟨1,fun _ => 0,fun _ _ => 0⟩

def times (f : Jet) (w : ℂ) (d : Bool → ℂ) : Jet where
  value := f.value*w
  first i := f.first i*w + f.value*d i
  second i j := f.second i j*w + f.first i*d j + f.first j*d i

def bound (n : ℕ) (f : Jet) : Prop := ‖f.value‖ ≤ (0.301:ℝ)^n ∧
  (∀ i, ‖f.first i‖ ≤ n * (0.301:ℝ)^n / 0.301) ∧
  ∀ i j, ‖f.second i j‖ ≤ (n:ℝ)^2 * (0.301:ℝ)^n / 0.301^2

theorem base : bound 0 start := by simp [bound,start]

theorem step {n : ℕ} {f : Jet} (b : bound n f) {w : ℂ} (v : ‖w‖ ≤ 0.301)
    {d : Bool → ℂ} (a : ∀ i, ‖d i‖ ≤ 1) : bound (n+1) (times f w d) := by
  obtain ⟨p,q,r⟩ := b
  unfold bound times
  simp only [norm_mul,pow_succ (0.301:ℝ) n,Nat.cast_add,Nat.cast_one]
  refine ⟨mul_le_mul p v (norm_nonneg _) (by positivity),?_,?_⟩
  · intro i
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (q i) v (norm_nonneg _) (by positivity))
      (mul_le_mul p (a i) (norm_nonneg _) (by positivity))).trans_eq ?_
    generalize (0.301:ℝ)^n = R
    ring
  · intro i j
    apply (norm_add_le _ _).trans
    refine (add_le_add_right (norm_add_le _ _) _).trans ?_
    rw [norm_mul,norm_mul,norm_mul]
    refine (add_le_add (add_le_add (mul_le_mul (r i j) v (norm_nonneg _) (by positivity))
      (mul_le_mul (q i) (a j) (norm_nonneg _) (by positivity)))
      (mul_le_mul (q j) (a i) (norm_nonneg _) (by positivity))).trans ?_
    have hn : 0 ≤ (0.301:ℝ)^n := by positivity
    generalize (0.301:ℝ)^n = R at hn ⊢
    norm_num at hn ⊢
    linarith only [hn]

def direction (b : Bool) : ℂ := if b then Complex.I else 1

theorem unit (b : Bool) : ‖direction b‖ ≤ 1 := by cases b <;> simp [direction]

def append (w : ℂ) (d : Bool → ℂ) (f : Jet) : ℕ → Jet
  | 0 => f
  | n+1 => times (append w d f n) w d

theorem extend {n : ℕ} {f : Jet} (b : bound n f) {w : ℂ} (v : ‖w‖ ≤ 0.301)
    {d : Bool → ℂ} (a : ∀ i, ‖d i‖ ≤ 1) (m : ℕ) : bound (n+m) (append w d f m) := by
  induction m with
  | zero => exact b
  | succ m h => exact step h v a

def mon (z : ℂ) (k l : ℕ) : Jet :=
  append (conj z) (fun i => conj (direction i)) (append z direction start k) l

theorem mon_bound {z : ℂ} (p : ‖z‖ ≤ 0.301) (k l : ℕ) : bound (k+l) (mon z k l) := by
  have b : bound k (append z direction start k) := by
    simpa only [zero_add] using extend base p unit k
  exact extend b (by simpa only [Complex.norm_conj] using p : ‖conj z‖ ≤ 0.301)
    (d:=fun i => conj (direction i)) (by intro i; rw [Complex.norm_conj]; exact unit i) l

theorem val (z : ℂ) (k l : ℕ) : (mon z k l).value = z^k * conj z^l := by
  have e (w : ℂ) (d : Bool → ℂ) (f : Jet) (n : ℕ) :
      (append w d f n).value = f.value * w^n := by
    induction n with
    | zero => simp [append]
    | succ n ih => simp only [append,times,ih,pow_succ,mul_assoc]
  rw [mon,e,e]
  simp [start]

#print axioms mon_bound
end Jet
end Tiles
end
end Klein.Stability
