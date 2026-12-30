import MomentSector
import MomentCovariance

/-! # Raw fields before any component bounds have been supplied -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Mirrors Quasi.Lens Deformation First
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000

structure Raw {X : Type} [MeasurableSpace X] (μ : Measure X) where
  g : Fin 3 → Lp ℂ 2 μ
  h : Fin 2 → Lp ℂ 2 μ
  q : Fin 3 → Lp ℂ ⊤ μ

namespace Raw
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (r : Raw μ)
def localAt (x : X) : Fiber := ⟨fun i => r.g i x,fun i => r.h i x,fun i => r.q i x⟩
def Law (a : Frame μ) : Prop :=
  ∀ i, ∀ᵐ x ∂μ, (r.localAt (a.g i x)).Align ((r.localAt x).transform i)

def state (x : X) : State := (r.localAt x).bundle false

theorem cov {a : Frame μ} (h : r.Law a) : Covariant a r.state := by
  intro i
  filter_upwards [h i] with x e
  exact e.act false
end Raw

attribute [local instance] Model.meas Model.finite
def Initial {m : Model} (a : TriangleCover m Triangle.P Triangle.Q) (r : Raw m.μ) : Prop :=
  ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q,
    (r.localAt (a.chart 0 z)).Align (disk Cub.actual (Triangle.cpx z))

#print axioms Raw.cov
end
end Bolza.Moment
