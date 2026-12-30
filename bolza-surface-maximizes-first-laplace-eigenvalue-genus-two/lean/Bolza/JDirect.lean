import JClassical
import JCrossing

/-! # The disk identity before orthonormalization

In an arbitrary pair of holomorphic forms the constant block is their
Gram matrix. Its contribution reduces to Kronecker deltas in an
orthonormal pair. -/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Moment Quasi Quasi.Surface Filter Topology
noncomputable section
attribute [local instance] Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 4700000
set_option maxRecDepth 25000
set_option synthInstance.maxHeartbeats 600000

variable {X : Geo.Moduli} {M : Uniformized X}
    (b : DiskBasis (area M.ν) M.cover)
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => M.cover x z))
    (forms : Fin 2 → OneForm M.centered)

theorem unnormalized (i : ℕ) (j k l m : Fin 2) :
    HasSum (fun n => F i (b.lam n) * blockPair
      (block (unitPair M.ν meas forms) (fun x => Real.sqrt (4*Real.pi) * b.φ n x)) j k l m)
      (bracketPair (unitPair M.ν meas forms) i j k l m -
        blockPair (block (unitPair M.ν meas forms) 1) j k l m * F i 0) :=
  raw_crossing _ (jets meas forms) (spectrum b.spectralData meas) (fun _ _ => rfl) i j k l m

theorem crossing (iso : Stereo.IsometricPair (unitPair M.ν meas forms))
    (i : ℕ) (j k l m : Fin 2) :
    HasSum (fun n => F i (b.lam n) * blockPair
      (block (unitPair M.ν meas forms) (fun x => Real.sqrt (4*Real.pi) * b.φ n x)) j k l m)
      (bracketPair (unitPair M.ν meas forms) i j k l m - constantPair j k l m * F i 0) :=
  all_orders b.spectralData meas forms iso i j k l m

#print axioms unnormalized
#print axioms crossing
end
end Bolza.Crossing.DiskOps
