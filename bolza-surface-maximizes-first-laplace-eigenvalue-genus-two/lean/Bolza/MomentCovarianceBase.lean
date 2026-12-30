import MomentFrame

/-! # Generator covariance in arbitrary orthonormal frames -/
namespace Bolza.Moment
open MeasureTheory Quasi.Mirrors
variable {X : Type} [MeasurableSpace X] {μ : Measure X}

def Covariant (a : Frame μ) (f : X → State) : Prop :=
  ∀ i, ∀ᵐ x ∂μ, Framed (f (a.g i x)) (State.act i (f x))

#print axioms Covariant
end Bolza.Moment
