import JOperators
import IComplexParseval
import JDivergePos
import JDiverge

/-! # Spectral crossing for an arbitrary pair of holomorphic forms

The scalar data specify real eigenfunctions in hyperbolic area. The
factor √(4π) changes their normalization to probability area. The theorem
works at every derivative order and for each choice of four indices.
-/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Moment Quasi Quasi.Surface Filter Topology
noncomputable section
attribute [local instance] Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 26000
set_option synthInstance.maxHeartbeats 600000

variable {X : Geo.Moduli} {M : Uniformized X}
    (s : SpectralData (area M.ν) M.cover)
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => M.cover x z))

def resolution : Resolution (area M.ν) M.cover :=
  s.resolution M.centered (Poincare.Center.stokes_scaled_of_charts M.centered M.charts
    (ENNReal.ofReal (4*Real.pi)) ENNReal.ofReal_ne_top)

theorem first : s.lam 0 = M.gap :=
  (resolution s).first (ν:=M.ν) rfl

def spectrum : (ladder M meas).WeakSpectrum M.gap where
  σ := s.lam
  ψ := fun i x => Real.sqrt (4*Real.pi) * s.φ i x
  expansion := fun hf hg => s.complex_parseval hf hg
  constant := constant M meas
  linear := linear M meas
  eigen := fun i => weak_scalar (c:=M.centered) meas M.charts _ (s.smooth i) (s.eigen i)
  first := first s
  sorted := s.ordered

variable (forms : Fin 2 → OneForm M.centered)
  (iso : Stereo.IsometricPair (unitPair M.ν meas forms))

theorem jets (i : Fin 2) :
    (ladder M meas).Generated (V (unitPair M.ν meas forms) i) := by
  have e : V (unitPair M.ν meas forms) i =
      (fun n x => repeated (diskForm M.centered (forms i).value x) n 0) :=
    funext (fun n => funext (unit_V M.ν meas forms i n))
  rw [e]
  exact generated M meas _

include iso in
theorem all_orders (i : ℕ) (a b d e : Fin 2) :
    HasSum (fun k => F i (s.lam k) * blockPair
      (block (unitPair M.ν meas forms) (fun x => Real.sqrt (4*Real.pi) * s.φ k x)) a b d e)
      (bracketPair (unitPair M.ν meas forms) i a b d e - constantPair a b d e * F i 0) :=
  weak_crossing _ (jets meas forms) (spectrum s meas) (fun _ _ => rfl) iso i a b d e

theorem diverges : Tendsto s.lam atTop atTop :=
  (resolution s).diverges M.centered ((resolution s).mode_pos M.centered M.charts 0)

def four : FourPoint (unitPair M.ν meas forms) M.gap :=
  weak_fourPoint _ (jets meas forms) (spectrum s meas) (fun _ _ => rfl) iso (diverges s)

#print axioms first
#print axioms spectrum
#print axioms jets
#print axioms all_orders
#print axioms diverges
#print axioms four
end
end Bolza.Crossing.DiskOps
