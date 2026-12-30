import HChosen
import JClassical
import NineteenMeasure

/-! # Scalar input off the central class -/
namespace Bolza.Geo
open Quasi.Surface
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] Crossing.Uniformized.prob

def ScalarSpectra (D : ChosenDisks) : Prop :=
  ∀ x, x ≠ Quintic.base.moduli → 3.838886 ≤ gapOf (familyOn D) x →
    Nonempty (DiskBasis (area (familyOn D x).ν) (familyOn D x).cover)

end
end Bolza.Geo
