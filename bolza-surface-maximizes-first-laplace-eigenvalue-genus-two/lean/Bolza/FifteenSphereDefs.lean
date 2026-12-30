import FifteenNorm

/-! Coordinates and integrals on the projective line. All mixed moments
are homogeneous of degree D and conjugate degree D, and are therefore
independent of the choice of phase for a unit lift. -/
namespace Bolza.Crossing
open MeasureTheory Finset
noncomputable section

def mono (D i : ℕ) (u v : ℂ) := u^(D-i)*v^i
def form (D : ℕ) (c : ℕ → ℂ) (u v : ℂ) :=
  ∑ i ∈ range (D+1), c i * mono D i u v
def bomb (D : ℕ) (c : ℕ → ℂ) :=
  ∑ i ∈ range (D+1), ‖c i‖^2 / (D.choose i : ℝ)
def conv (D : ℕ) (c : ℕ → ℂ) (k : ℕ) :=
  ∑ i ∈ (range (D+1)).filter (fun i => i ≤ k ∧ k-i ≤ D), c i * c (k-i)
def mixed (D i j : ℕ) (u v : ℂ) :=
  mono D i u v * star (mono D j u v)

variable {Ω : Type} [MeasurableSpace Ω]

structure Orthogonal (ν : Measure Ω) (ρ : Ω → ℝ) (u v : Ω → ℂ) : Prop where
  int : ∀ D i j, i ≤ D → j ≤ D →
    Integrable (fun x => (ρ x:ℂ) * mixed D i j (u x) (v x)) ν
  gram : ∀ D i j, i ≤ D → j ≤ D →
    (∫ x, (ρ x:ℂ) * mixed D i j (u x) (v x) ∂ν) =
      if i = j then 1 / (((D:ℂ)+1) * (D.choose i:ℂ)) else 0

end
end Bolza.Crossing
