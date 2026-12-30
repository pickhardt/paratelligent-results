import IRiemannCore
import HFirstKind
import RealGenerators

/-! # The period plane of an arbitrary smooth monic quintic

The upper bound uses isotropy. For the lower bound, integration over
the two sheets shows that the two elementary forms have independent
periods. The comparison applies in the same basis to every first-kind
form, including ones specified only through local regularity.
-/
namespace Bolza.Geo
open PeriodHodge MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000

namespace Quintic
theorem linear_first (q : Quintic) (u v : ℂ) : q.FirstKind (fun z => u+v*z) := by
  have one : q.FirstKind (fun _ => (1:ℂ)) := by simpa using q.elementary 0
  have x : q.FirstKind (fun z => z) := by simpa using q.elementary 1
  have e : (fun z => u+v*z) = u • (fun _ => (1:ℂ)) + v • (fun z => z) := by
    funext z
    simp
  rw [e]
  exact (one.smul u).add (x.smul v)
end Quintic

namespace Paths
variable {q : Quintic} (p : Paths q)

def columns : (Fin 2 → ℂ) →ₗ[ℂ] Ambient where
  toFun a := p.period (fun z => a 0 + a 1*z)
  map_add' a b := by
    rw [← p.period_add (q.linear_first (a 0) (a 1)) (q.linear_first (b 0) (b 1))]
    apply congrArg p.period
    funext z
    simp only [Pi.add_apply]
    ring
  map_smul' c a := by
    rw [RingHom.id_apply,← p.period_smul]
    apply congrArg p.period
    funext z
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

def Pairing : Prop := ∀ f g, q.FirstKind f → q.FirstKind g →
  SheetPair.Relation q.f (SheetPair.form f) (SheetPair.form g) (p.period f) (p.period g)

variable {p} (h : p.Pairing)
include h

theorem Pairing.linear (u v : ℂ) :
    cross (p.period (fun z => u+v*z)) (bar (p.period (fun z => u+v*z))) =
      -4 * Complex.I * ((∫ z : ℂ, ‖u+v*z‖^2 / ‖q.f z‖ : ℝ) : ℂ) :=
  (h _ _ (q.linear_first u v) (q.linear_first u v)).square

theorem Pairing.rank : Module.finrank ℂ p.plane = 2 := by
  apply le_antisymm
  · exact rank_at_most_two _ (p.isotropic fun f g a b => (h _ _ a b).isotropic)
  · apply rank_at_least_two _ p.columns (fun w => p.mem (q.linear_first _ _))
    intro w hw
    have r := q.linear_first (w 0) (w 1)
    have e := (h _ _ r r).faithful (q.horner.count q.simple).1 hw
    funext i
    fin_cases i
    · exact e.1
    · exact e.2

theorem Pairing.nonneg (v : Ambient) (hv : v ∈ p.plane) :
    0 ≤ (factor * cross v (bar v)).re := by
  obtain ⟨f,a,rfl⟩ := p.generators v hv
  exact (h _ _ a a).positive

#print axioms Pairing.rank
#print axioms Pairing.nonneg
end Paths
end
end Bolza.Geo
