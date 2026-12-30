import IFrameLaws
import IComplexParseval
import IRealParseval

/-! The scalar eigenfunctions are normalized in area. Multiplication by
√(4π) converts them to the probability convention of the disk frames. -/
namespace Bolza.Crossing
open MeasureTheory Moment Quasi Quasi.Surface
noncomputable section
attribute [local instance] Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 21000
variable {X : Geo.Moduli} {M : Uniformized X}

def FrameLaws.spectrum (a : FrameLaws M) (b : Eigenbasis M) : DiskSpectrum M where
  ladder := a.ladder
  scalar := {
    σ := b.data.lam
    ψ := fun i x => Real.sqrt (4*Real.pi) * b.data.φ i x
    expansion := fun hf hg => b.data.complex_parseval hf hg
    constant := a.constant
    eigen := fun i => b.eigen a i _
    first := b.gap
    sorted := b.data.ordered
    unbounded := b.diverges
  }
  forms := a.forms

theorem FrameLaws.all_orders (a : FrameLaws M) (b : Eigenbasis M)
    (c : CurveInputs M) (i : ℕ) (j k l m : Fin 2) :
    HasSum (fun n => F i (b.data.lam n) * blockPair
      (block c.pair (fun x => Real.sqrt (4*Real.pi) * b.data.φ n x)) j k l m)
      (bracketPair c.pair i j k l m - constantPair j k l m * F i 0) :=
  (a.spectrum b).all_orders c i j k l m

#print axioms FrameLaws.spectrum
#print axioms FrameLaws.all_orders
end
end Bolza.Crossing
