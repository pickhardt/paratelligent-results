import MomentCovariance
import MomentOrth
import MomentPartners

/-! # Reflection parity and orthogonality for the companion fields -/
namespace Bolza.Moment.Data
open MeasureTheory First Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (d : Data μ)
open Quasi.Mirrors
variable {a : Frame μ}

theorem orth (h : ∀ b, Covariant a (d.tensors b)) : d.Orth :=
  fun b => orthogonal a ((d.h 0).val b) ((d.h 1).val b) (h b).cross

theorem parity (o : d.Orth) (v : Scalars μ) (h : Covariant a (d.tensors true)) :
    ((d.fields o v).component d.plus).Even ∧ ((d.fields o v).component d.minus).Odd :=
  h.parity

#print axioms orth
#print axioms parity
end
end Bolza.Moment.Data
