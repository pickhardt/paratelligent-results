import Mathlib.Data.Real.Basic
namespace Klein.KDensity
noncomputable section

structure Point where
  r : ℝ
  θ : ℝ
  nonneg : 0 ≤ r
  radius : r ≤ 301/1000

/- Integration over the coordinates of the tiles, with arbitrary positive
weight of total mass m. Geometric applications identify each pushed-forward
measure separately. -/
def Bounded (f : Point → ℝ) := ∃ a b, ∀ z, a ≤ f z ∧ f z ≤ b

/-- Only bounded functions enter this monotonicity axiom. A finite
integral cannot act linearly on all functions with no boundedness or
integrability restriction. -/
structure Samples (m : ℝ) where
  eval : (Point → ℝ) → ℝ
  mono : ∀ {f g}, Bounded f → Bounded g → f ≤ g → eval f ≤ eval g
  constant : ∀ b, eval (fun _ => b) = b*m

theorem Samples.compare {m l u : ℝ} (s : Samples m) {f : Point → ℝ}
    (h : ∀ z, l ≤ f z ∧ f z ≤ u) : l*m ≤ s.eval f ∧ s.eval f ≤ u*m := by
  have bf : Bounded f := ⟨l,u,h⟩
  have bc (a : ℝ) : Bounded (fun _ => a) := ⟨a,a,fun _ => ⟨le_rfl,le_rfl⟩⟩
  rw [← s.constant l,← s.constant u]
  exact ⟨s.mono (bc _) bf (fun z => (h z).1), s.mono bf (bc _) (fun z => (h z).2)⟩

end
end Klein.KDensity
