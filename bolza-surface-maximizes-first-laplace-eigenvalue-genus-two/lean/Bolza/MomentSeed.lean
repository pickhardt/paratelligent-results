import MomentLift
import MomentPhase
import MomentDensity
import MomentScalars
import MomentCovarianceBase

/-! # The eight independent components

Only the three first gradients, two auxiliary gradients and three
complex weights are supplied. The second weight triple and the
density are derived. All equations on representatives hold almost
everywhere. -/
namespace Bolza.Moment
open MeasureTheory Quasi Quasi.Mirrors Quasi.Lens Deformation First
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 19000

structure Seed {X : Type} [MeasurableSpace X] (μ : Measure X) where
  g : Fin 3 → Sample (Lp ℂ 2 μ) 2 allowance.f
  h : Fin 2 → Sample (Lp ℂ 2 μ) 3 allowance.e
  q : Fin 3 → Weight μ

namespace Seed
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (s : Seed μ)

def atX (b : Bool) (x : X) : Fiber :=
  ⟨fun i => (s.g i).val b x,fun i => (s.h i).val b x,fun i => (s.q i).val b x⟩

def Size : Prop := ∀ b, ∀ᵐ x ∂μ, rms (s.atX b x).q ≤ 0.096

def Law (a : Frame μ) : Prop :=
  ∀ b i, ∀ᵐ x ∂μ, (s.atX b (a.g i x)).Align ((s.atX b x).transform i)

def data (size : s.Size) : Data μ :=
  ⟨s.g,s.h,fun i => rotate (s.q i),s.q,average s.q size⟩

theorem tensors (size : s.Size) (b : Bool) :
    ∀ᵐ x ∂μ, (s.data size).tensors b x = (s.atX b x).bundle b := by
  filter_upwards [ae_all_iff.mpr (fun i => rotate_ae (s.q i) b),
    average_ae s.q size b] with x hx e
  cases b
  · change State.mk _ _ _ (fun i => (rotate (s.q i)).val false x) _
      (((average s.q size).val false x).re) = _
    rw [funext hx,e,Complex.ofReal_re]
    rfl
  · change State.mk _ _ _ (fun i => (rotate (s.q i)).val true x) _ 0 = _
    rw [funext hx]
    rfl

theorem covariant {a : Frame μ} (h : s.Law a) (size : s.Size) (b : Bool) :
    Covariant a ((s.data size).tensors b) := by
  intro i
  have e := s.tensors size b
  filter_upwards [e,(a.mp i).quasiMeasurePreserving.ae e,h b i] with x hx hy k
  rw [hy,hx]
  exact k.act b

#print axioms data
#print axioms tensors
#print axioms covariant
end Seed
end
end Bolza.Moment
