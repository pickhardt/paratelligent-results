import IJetMode
import HCurve

/-! # Scalar spectral input formulated before choosing a pair of forms

The same first-order calculus applies to every holomorphic one-form.
No four-index tensor or integral identity is part of the data. -/
namespace Bolza.Crossing
open MeasureTheory Moment
noncomputable section
attribute [local instance] Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 18000

variable {X : Geo.Moduli} {M : Uniformized X}

structure DiskSpectrum (M : Uniformized X) where
  ladder : Ladder M.ν
  scalar : ladder.Spectrum M.gap
  forms : ∀ a : OneForm M.centered,
    ladder.Generated (fun n x => repeated (diskForm M.centered a.value x) n 0)

namespace DiskSpectrum
variable (s : DiskSpectrum M) (c : CurveInputs M)

theorem jets (a : Fin 2) : s.ladder.Generated (V c.pair a) := by
  have e : V c.pair a =
      (fun n x => repeated (diskForm M.centered (c.forms a).value x) n 0) :=
    funext (fun n => funext (unit_V M.ν c.meas c.forms a n))
  rw [e]
  exact s.forms _

theorem all_orders (i : ℕ) (a b d e : Fin 2) :
    HasSum (fun k => F i (s.scalar.σ k) * blockPair (block c.pair (s.scalar.ψ k)) a b d e)
      (bracketPair c.pair i a b d e - constantPair a b d e * F i 0) :=
  Moment.crossing c.pair (s.jets c) s.scalar (fun _ _ => rfl) c.isometric i a b d e

def four : FourPoint c.pair M.gap :=
  fourPoint c.pair (s.jets c) s.scalar (fun _ _ => rfl) c.isometric

#print axioms all_orders
#print axioms four
end DiskSpectrum
end
end Bolza.Crossing
