import PeriodRiseCoords
import PeriodGraphResidue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Independence of the four reference periods follows from the
residue pairings and injectivity of the marked period map. -/
namespace Bolza.PC.Monic
open PeriodHodge (Cohom)
noncomputable section
set_option maxHeartbeats 1500000
variable {S : ℝ} (m : Monic S)

theorem independent : LinearIndependent ℂ (fun i : Fin 4 => m.form i.val) := by
  have h0 : m.scale ≠ 0 := by
    intro e
    have a := m.pairings.2
    rw [e,norm_zero,zero_mul] at a
    exact zero_ne_one a
  have h2 : (m.form 2).2 1 ≠ 0 := by
    intro e
    have a := m.pairings.2
    rw [e,norm_zero,mul_zero] at a
    exact zero_ne_one a
  have h3 : (m.form 3).2 0 ≠ 0 := by
    intro e
    have a := m.pairings.1
    rw [e,norm_zero,mul_zero] at a
    norm_num at a
  rw [Fintype.linearIndependent_iff]
  intro g h i
  rw [Fin.sum_univ_four] at h
  change g 0 • m.form 0 + g 1 • m.form 1 + g 2 • m.form 2 + g 3 • m.form 3 = 0 at h
  rw [m.zero,m.one,m.second,m.third] at h
  fin_cases i
  · have a := congrArg (fun x : Cohom => x.1 0) h
    simpa [Pi.single_apply,h0] using a
  · have a := congrArg (fun x : Cohom => x.1 1) h
    simpa [Pi.single_apply,h0] using a
  · have a := congrArg (fun x : Cohom => x.2 1) h
    simpa [Pi.single_apply,h2] using a
  · have a := congrArg (fun x : Cohom => x.2 0) h
    simpa [Pi.single_apply,h3] using a

/-- Integration on a marked homology basis separates cohomology classes. -/
structure Marking (γ : Fin 4 → Cycle) where
  periods : Cohom →ₗ[ℂ] (Fin 4 → ℂ)
  faithful : Function.Injective periods
  reference : ∀ i : Fin 4, periods (m.form i.val) = Cycle.reference γ i

namespace Marking
variable {m} {γ : Fin 4 → Cycle} (a : m.Marking γ)
include a in
theorem independent : Cycle.Independent γ := by
  have key : Cycle.reference γ = a.periods ∘ (fun i : Fin 4 => m.form i.val) :=
    funext fun i => (a.reference i).symm
  rw [Cycle.Independent,key]
  exact m.independent.map' _ (LinearMap.ker_eq_bot.mpr a.faithful)

#print axioms independent
end Marking
end
end Bolza.PC.Monic
