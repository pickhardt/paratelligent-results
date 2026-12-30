import PeriodSymTrace

/-! Product-pairing formula for the first variation of periods. -/
namespace Bolza.PeriodSym
noncomputable section
variable {H Y : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Q carries the weighted differential inner product. The span condition
and norm identify the harmonic parameter with its quadratic differential. -/
structure Evidence (L : H →ₗ[ℝ] Y) where
  Q : Type
  [qg : NormedAddCommGroup Q]
  [qs : InnerProductSpace ℂ Q]
  products : Products Q
  mass : Mass products
  identify : ∀ h, ∃ u v w : ℂ,
    let q := u • products.x + v • products.y + w • products.z
    ‖q‖ = ‖h‖ ∧ ‖L h‖^2 = products.paired q

namespace Evidence
variable {L : H →ₗ[ℝ] Y} (a : Evidence L)
attribute [local instance] Evidence.qg Evidence.qs

def trace : ℝ := a.products.trace
theorem traceBound : 1 ≤ 3.1416*a.trace := a.mass.traceBound

theorem scalar (h : H) : a.trace * ‖h‖^2 = 3*‖L h‖^2 := by
  obtain ⟨u,v,w,m,e⟩ := a.identify h
  rw [← m,e]
  exact a.products.scalar u v w

#print axioms traceBound
#print axioms scalar
end Evidence
end
end Bolza.PeriodSym
