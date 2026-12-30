import NineteenRealization
import NineteenValues

/-! # Transfer of the three scalar samples to the deformation argument -/
namespace Bolza.Quasi.Surface.Realization
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 13000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)
    (centered : Tube.Centered p) (iso : Isometric p q.orbit.mirrors)

def scalar (i : Fin 3) : First.Sample (Lp ℝ 2 (area ν)) 1 (fixedLoss Cub.actual).f := by
  have h := (q.multiplicity centered iso).1
  exact (q.input centered).scalarSample (q.cluster centered).some
    ⟨(h 1).mpr (by decide),(h 2).mpr (by decide)⟩ Cub.actual i

theorem norm_one (i : Fin 3) : ‖(q.scalar centered iso i).field‖ = 1 := by
  have h := (q.multiplicity centered iso).1
  exact (q.input centered).projection_unit (q.cluster centered).some
    ⟨(h 1).mpr (by decide),(h 2).mpr (by decide)⟩ i

theorem support (i : Fin 3) (k : ℕ) (ne : withZero q.res.lam k ≠ q.res.lam 0) :
    ⟪q.res.b.fn k,(q.scalar centered iso i).field⟫_ℝ = 0 :=
  (q.input centered).spectral (q.cluster centered).some i k ne

theorem source (i : Fin 3) : (q.scalar centered iso i).poly =
    ‖q.trials.t.poly i‖⁻¹ • q.trials.t.poly i := rfl

#print axioms scalar
#print axioms norm_one
#print axioms support
end
end Bolza.Quasi.Surface.Realization
