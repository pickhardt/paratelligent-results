import HBlockPair
import HBracketPair

/-! # Two contractions of a single four-index spectral identity

Here (a,b,c,d) labels the external slots in order (1,2,4,3).
The spectral input is stated separately at each test order. Only finite
sums commute with its limit, so no rearrangement of a spectral series is
involved.
-/
namespace Bolza.Crossing
open MeasureTheory Filter Topology Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

def constantPair (a b c d : Fin 2) : ℝ := if a = c ∧ b = d then 1 else 0

structure FourPoint (P : JetPair μ) (gap : ℝ) where
  σ : ℕ → ℝ
  mult : ℕ → ℕ
  ψ : ∀ k, Fin (mult k) → X → ℝ
  first : σ 0 = gap
  sorted : Monotone σ
  unbounded : Tendsto σ atTop atTop
  spectral : ∀ i, i < 40 → ∀ a b c d : Fin 2,
    Tendsto (fun n => ∑ k ∈ range n, F i (σ k) *
      ∑ r, blockPair (block P (ψ k r)) a b c d)
      atTop (𝓝 (bracketPair P i a b c d - constantPair a b c d * F i 0))

namespace FourPoint
variable {P : JetPair μ} {gap : ℝ} (h : FourPoint P gap)

theorem direct (i : ℕ) (hi : i < 40) :
    Tendsto (fun n => ∑ k ∈ range n, F i (h.σ k) *
      ∑ r, traceSquare (block P (h.ψ k r)))
      atTop (𝓝 (totalBracket P i - 4 * F i 0)) := by
  have L := ((h.spectral i hi 0 0 0 0).add (h.spectral i hi 0 1 0 1)).add
    ((h.spectral i hi 1 0 1 0).add (h.spectral i hi 1 1 1 1))
  rw [← bracket_direct]
  simp only [← block_direct,Fin.sum_univ_two,sum_add_distrib,mul_add]
  simp [constantPair] at L
  convert L using 2 <;> ring

theorem exchanged (i : ℕ) (hi : i < 40) :
    Tendsto (fun n => ∑ k ∈ range n, F i (h.σ k) *
      ∑ r, squareSum (block P (h.ψ k r)))
      atTop (𝓝 ((eps i : ℝ) * totalBracket P i - 2 * F i 0)) := by
  have L := ((h.spectral i hi 0 0 0 0).add (h.spectral i hi 0 1 1 0)).add
    ((h.spectral i hi 1 0 0 1).add (h.spectral i hi 1 1 1 1))
  rw [← bracket_exchanged]
  simp only [← block_exchanged,Fin.sum_univ_two,sum_add_distrib,mul_add]
  simp [constantPair] at L
  convert L using 2 <;> ring

def contractions : Contractions P gap :=
  ⟨h.σ,h.mult,h.ψ,h.first,h.sorted,h.unbounded,h.direct,h.exchanged⟩

#print axioms contractions
end FourPoint
end
end Bolza.Crossing
