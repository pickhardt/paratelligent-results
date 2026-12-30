import ILadderJet

/-! # Moving the whole tower back to scalar weight

One scalar eigenvector suffices for the recurrence. The single-step adjoint
rule gives the spectral multiplier before invoking any infinite sum.
-/
namespace Bolza.Crossing.Moment
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem dot_scale (μ : Measure X) (f g : X → ℂ) (r : ℝ) :
    dot μ f (r • g) = (r:ℂ) * dot μ f g := by
  rw [dot,dot,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.smul_apply,Complex.real_smul,Complex.star_def,map_mul,Complex.conj_ofReal]
  ring

def product (n : ℕ) (t : ℝ) := ∏ j ∈ Finset.range n, node j t

namespace Ladder
variable (A : Ladder μ)

def Eigen (t : ℝ) (g : X → ℂ) := A.S 0 g ∧ A.L 1 (A.R 0 g) = t • g

def descend : (n : ℕ) → (X → ℂ) → X → ℂ
  | 0, u => u
  | n+1, u => descend n (A.L (n+1) u)

variable {A} {f g : X → ℂ} {t : ℝ}

theorem smooth_tower (h : A.S 0 f) (n : ℕ) : A.S n (A.tower f n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact A.up _ _ ih

theorem smooth_descend (n : ℕ) (h : A.S n f) : A.S 0 (A.descend n f) := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih => exact ih (A.low _ _ h)

theorem Eigen.step (h : A.Eigen t g) (n : ℕ) :
    A.L (n+1) (A.tower g (n+1)) = node n t • A.tower g n := by
  induction n with
  | zero => simpa [tower,node] using h.2
  | succ n ih =>
    rw [tower,A.comm n _ (smooth_tower h.1 _),ih,A.scale _ _ _ (smooth_tower h.1 _)]
    change node n t • A.tower g (n+1) + _ = _
    rw [← add_smul]
    congr 1
    unfold node
    push_cast
    ring

theorem transfer (hg : A.S 0 g) (n : ℕ) (hf : A.S n f) :
    dot μ (A.descend n f) g = dot μ f (A.tower g n) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [descend,ih (A.low _ _ hf),tower,dot_flip μ _ (A.R n _),
      A.adj n _ _ (smooth_tower hg _) hf,← dot_flip]

theorem Eigen.multiplier (h : A.Eigen t g) (hf : A.S 0 f) (n : ℕ) :
    dot μ (A.tower f n) (A.tower g n) = (product n t : ℂ) * dot μ f g := by
  induction n with
  | zero => simp [tower,product]
  | succ n ih =>
    rw [tower,A.adj n _ _ (smooth_tower hf _) (smooth_tower h.1 _),
      h.step n,dot_scale,ih]
    unfold product
    rw [Finset.prod_range_succ,Complex.ofReal_mul]
    ring

theorem Eigen.scalar (h : A.Eigen t g) (hf : A.S 0 f) (n : ℕ) :
    dot μ (A.descend n (A.tower f n)) g = (product n t : ℂ) * dot μ f g := by
  rw [transfer h.1 _ (smooth_tower hf _),h.multiplier hf]

#print axioms Eigen.scalar
end Ladder
end
end Bolza.Crossing.Moment
