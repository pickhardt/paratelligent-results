import FifteenInput

/-! # From the two index contractions to the nonnegative channels

The direct contraction sums |tr C|² and the exchanged contraction
sums the squared Hilbert–Schmidt norm. The constant mode contributes
4 and 2, respectively. The parity sign belongs to the second identity.
No simultaneous diagonalization of the coefficient matrices is used. -/
namespace Bolza.Crossing
open MeasureTheory Filter Topology Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

abbrev Block2 := Fin 2 → Fin 2 → ℂ
def traceSquare (C : Block2) : ℝ := ‖C 0 0 + C 1 1‖^2
def squareSum (C : Block2) : ℝ := ∑ i, ∑ j, ‖C i j‖^2

theorem traceSquare_le (C : Block2) : traceSquare C / 2 ≤ squareSum C := by
  simp only [squareSum,traceSquare,Fin.sum_univ_two]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (C 0 0) (C 1 1)) 2
  nlinarith only [h,sq_nonneg (‖C 0 0‖ - ‖C 1 1‖),sq_nonneg ‖C 0 1‖,sq_nonneg ‖C 1 0‖]

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

def totalBracket (P : JetPair μ) (i : ℕ) : ℝ :=
  factor i ^ 2 * (∑ j, ∑ k, P.mass i j k)

def block (P : JetPair μ) (g : X → ℝ) : Block2 := fun i j =>
  ∫ x, P.u i 0 x * star (P.u j 0 x) * (g x : ℂ) ∂μ

structure Contractions (P : JetPair μ) (d : ℝ) where
  σ : ℕ → ℝ
  mult : ℕ → ℕ
  ψ : ∀ k, Fin (mult k) → X → ℝ
  first : σ 0 = d
  sorted : Monotone σ
  unbounded : Tendsto σ atTop atTop
  direct : ∀ i, i < 40 →
    Tendsto (fun n => ∑ k ∈ range n, F i (σ k) * ∑ a, traceSquare (block P (ψ k a)))
      atTop (𝓝 (totalBracket P i - 4 * F i 0))
  exchanged : ∀ i, i < 40 →
    Tendsto (fun n => ∑ k ∈ range n, F i (σ k) * ∑ a, squareSum (block P (ψ k a)))
      atTop (𝓝 ((eps i : ℝ) * totalBracket P i - 2 * F i 0))

namespace Contractions
variable {P : JetPair μ} {d : ℝ} (h : Contractions P d)

def D (k : ℕ) := ∑ a, traceSquare (block P (h.ψ k a))
def E (k : ℕ) := ∑ a, squareSum (block P (h.ψ k a))
def Q (k : ℕ) := h.D k / 4
def T (k : ℕ) := (h.E k - h.D k / 2) / 3

theorem positive (k : ℕ) : 0 ≤ h.Q k ∧ 0 ≤ h.T k := by
  constructor
  · unfold Q D traceSquare
    positivity
  · apply div_nonneg _ (by norm_num : (0:ℝ) ≤ 3)
    apply sub_nonneg.mpr
    rw [D,sum_div]
    exact sum_le_sum (fun _ _ => traceSquare_le _)

theorem trace_limit (i : ℕ) (hi : i < 40) :
    Tendsto (fun n => ∑ k ∈ range n, F i (h.σ k) * h.T k)
      atTop (𝓝 ((eps i : ℝ) * P.H i)) := by
  have v := ((h.exchanged i hi).sub ((h.direct i hi).div_const 2)).div_const 3
  have e : ((eps i : ℝ) * totalBracket P i - 2 * F i 0 -
      (totalBracket P i - 4 * F i 0) / 2) / 3 = (eps i : ℝ) * P.H i := by
    unfold eps JetPair.H totalBracket
    split <;> push_cast <;> ring
  rw [e] at v
  refine Tendsto.congr' (Eventually.of_forall ?_) v
  intro n
  simp only [Pi.sub_apply,Pi.div_apply,Pi.ofNat_apply,T,D,E]
  rw [sum_div,← sum_sub_distrib,sum_div]
  exact sum_congr rfl (fun k _ => by ring)

theorem mixed_limit (i : ℕ) (hi : i < 40) :
    Tendsto (fun n => ∑ k ∈ range n, F i (h.σ k) * (h.Q k - h.T k/2))
      atTop (𝓝 (P.H i - F i 0)) := by
  have v := ((h.direct i hi).div_const 4).sub ((h.trace_limit i hi).div_const 2)
  have e : (totalBracket P i - 4 * F i 0) / 4 - (eps i : ℝ) * P.H i / 2 =
      P.H i - F i 0 := by
    unfold eps JetPair.H totalBracket
    split <;> push_cast <;> ring
  rw [e] at v
  refine Tendsto.congr' (Eventually.of_forall ?_) v
  intro n
  simp only [Pi.sub_apply,Pi.div_apply,Pi.ofNat_apply,Q,D]
  rw [sum_div,sum_div,← sum_sub_distrib]
  exact sum_congr rfl (fun k _ => by ring)

def expansion : Expansion P d :=
  ⟨h.σ,h.Q,h.T,h.first,h.sorted,h.unbounded,fun k => (h.positive k).1,
    fun k => (h.positive k).2,h.mixed_limit,h.trace_limit⟩

#print axioms expansion
end Contractions
end
end Bolza.Crossing
