import HSixOriented
import TwentyFields
import ProjLawJet

/-! # Signed germs of the marked surface action

The three isometries on every centered chart come from the chosen
disk lifts. Restriction to half-scale coordinates gives the germs
used in the gradient and quadratic differential laws.
-/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Filter Metric Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

theorem oriented_action (i : Fin 3) (y : X) :
    ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, (∀ w : ℂ, ‖w‖ < 1 →
      q.mirrors.g i (p y w) = p (q.mirrors.g i y) (A w)) ∧
      ∀ v, A v = A 1 * orientedPart i v := by
  fin_cases i
  · exact oriented_transport centered oriented_star (fun _ => star_inside) q.lift.flip y
  · exact oriented_transport centered oriented_spin (fun _ => spin_inside) q.lift.rot y
  · exact oriented_transport centered oriented_circle (fun _ => circle_inside) q.lift.cross y

def mirrorGerm : MirrorGerm p q.mirrors where
  A i x := (q.oriented_action i x).choose
  germ i x := by
    have e := (q.oriented_action i x).choose_spec.1
    filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 2)] with z hz
    rw [mem_ball,dist_zero_right] at hz
    have small : ‖z/2‖ < 1 := by
      rw [norm_div,Complex.norm_ofNat]
      linarith
    have half (v : ℂ) : v/2 = (1/2:ℝ) • v := by
      rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
      ring
    rw [Tube.scaled,e _ small,Tube.scaled,half,map_smul,← half]
  orient i x := (q.oriented_action i x).choose_spec.2

theorem mirror_action (i : Fin 3) (y : X) (w : ℂ) (hw : ‖w‖ < 1) :
    q.mirrors.g i (p y w) = p (q.mirrors.g i y) (q.mirrorGerm.A i y w) :=
  (q.oriented_action i y).choose_spec.1 w hw

#print axioms mirrorGerm
#print axioms mirror_action
end
end Bolza.Quasi.Surface.Layout
