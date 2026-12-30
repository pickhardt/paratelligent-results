import PeriodRiseReconstruction
import PeriodGraphMonic

/-! Identifying the transported subspace is a consequence of the
period identities, without an independent hypothesis on its graph. -/
namespace Bolza.PC.Monic.Marking
open PeriodHodge (Cohom)
noncomputable section
variable {S : ℝ} {m : Monic S} {γ : Fin 4 → Cycle} (a : m.Marking γ)

theorem column_eq (C : ℕ → ℕ → ℂ) (j : Fin 2) (ν : Cohom)
    (e : ∀ h < 4, C h j.val = Cycle.readPeriod γ a.independent h (a.periods ν)) :
    m.column C j = ν := a.reconstruct_four (fun i => C i j.val) ν e

theorem plane_eq (C : ℕ → ℕ → ℂ) (ν : Fin 2 → Cohom)
    (e : ∀ j : Fin 2, ∀ h < 4, C h j.val =
      Cycle.readPeriod γ a.independent h (a.periods (ν j))) :
    m.plane C = Submodule.span ℂ (Set.range ν) := by
  have cols : m.column C = ν := funext fun j => a.column_eq C j (ν j) (e j)
  rw [Monic.plane,cols]

#print axioms column_eq
#print axioms plane_eq
end
end Bolza.PC.Monic.Marking
