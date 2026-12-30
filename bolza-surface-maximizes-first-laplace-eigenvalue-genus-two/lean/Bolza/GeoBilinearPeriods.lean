import GeoBilinearForms
import PeriodArcReference

/-! The two surface-theoretic inputs are stated for arbitrary differentials,
in the ordinary symplectic basis of curves ordered A₁,A₂,B₁,B₂.  Their
periods are literal line integrals, without Hodge or area normalization. -/
namespace Bolza.PC.Bilinear
open PeriodHodge (Ambient)
noncomputable section

def rawPeriods (γ : Fin 4 → Cycle) (f : Diff) : Ambient :=
  fun i => ∫ t in Set.Ioc (0:ℝ) 1, deriv (γ i).x t * f ((γ i).x t) ((γ i).y t)

theorem raw_monic (γ : Fin 4 → Cycle) (i : Fin 4) :
    rawPeriods γ (monic i.val) = Cycle.reference γ i := by
  funext j
  simp [rawPeriods,monic,Cycle.reference,Cycle.period,Cycle.form,alpha,div_eq_mul_inv]

def cross (u v : Ambient) : ℂ :=
  u 0 * v 2 + u 1 * v 3 - (v 0 * u 2 + v 1 * u 3)

/-- The coefficient of t⁻¹ in F dg, where dF has coefficients a and dg
has coefficients b. The primitive of the first form vanishes at zero.
Only the finite principal part of the second form can contribute. -/
def productResidue (a b : ℤ → ℂ) : ℂ :=
  ∑' n : ℤ, a n / ((n:ℂ) + 1) * b (-2 - n)

/-- The basis consists of closed representatives of a symplectic homology
basis, disjoint from the ramification locus. The comparison map evaluates
the periods on four additional homology classes. The bilinear identity
uses the orientation Aᵢ ⋅ Bⱼ = δᵢⱼ. -/
structure Data (ev : Ambient →ₗ[ℂ] Ambient) where
  basis : Fin 4 → Cycle
  deRham : ∀ f : Diff, Regular f → Nonempty (Expansion f) →
    ev (rawPeriods basis f) = rawPeriods circles f
  bilinear : ∀ f g : Diff, Regular f → Regular g →
    ∀ (a : Expansion f) (b : Expansion g), (∀ k < 0, a.coeff k = 0) →
      cross (rawPeriods basis f) (rawPeriods basis g) =
        2 * (Real.pi:ℂ) * Complex.I * productResidue a.coeff b.coeff

namespace Data
variable {ev : Ambient →ₗ[ℂ] Ambient} (a : Data ev)

def raw (j : ℕ) : Ambient := rawPeriods a.basis (monic j)

theorem comparison (i : Fin 4) : ev (a.raw i.val) = Cycle.reference circles i :=
  (a.deRham _ (monic_regular _ (finite_regular i.val))
    ⟨expand (Laurent.expansion i.val)⟩).trans (raw_monic circles i)

#print axioms comparison
end Data
end
end Bolza.PC.Bilinear
