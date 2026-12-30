import WCouplingBase
import WCouplingSum
import WAux

/-! # Coupling of the first gradients with the two-mode correction

The signed difference cancels the even Beltrami direction. The odd
mixed matrix is scalar and has trace β. Its contraction with the
correction rows yields exactly the term in the Rayleigh numerator.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 21000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}

namespace Quadratics
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q) (s : SectorScalars q) (l : SixDisks q)
    {lam : ℝ} (hl : 0 ≤ lam)

theorem coupling (v w : First.V) {t₀ : ℝ} (ht : 0 < t₀) :
    t₀^2 * avg (fun j => ∫ x,
      Correct.V (Deformation.combine v w (m.row t x) / (t₀:ℂ))
        (grad p (q.firstRep c b.iso j) x) ((m.auxModes c h s l hl w t₀).b j x) -
      Correct.V (Deformation.combine v (-w) (m.row t x) / (t₀:ℂ))
        (grad p (q.firstRep c b.iso j) x) ((m.auxModes c h s l hl w t₀).b j x) ∂area ν) =
      -2 * gamma * ((m.samples c h s l).coeff hl).β / 9 * First.sq w := by
  refine Cross.aggregate (m.mixed_covariant c h l)
    (fun i j => (Cross.entry (h.firstT c b.iso) h.gluedE m.corrected i j).1)
    _ (m.beta_trace c h s l hl) w ht _ ?_
  intro j
  filter_upwards [ae_all_iff.mpr (m.point_rep t),h.firstT_ae c b.iso j,
    q.aux_gradient_ae 0 (h.pair_meas 0),q.aux_gradient_ae 1 (h.pair_meas 1)] with x z e u r
  have row : m.row t x = (m.mixed c h x).minus := funext z
  have g : grad p (q.firstRep c b.iso j) x = star ((m.mixed c h x).g j) := by
    change _ = star (h.firstT c b.iso j x)
    rw [e,star_star]
  let f := (m.auxModes c h s l hl w t₀).gradients
  have k : f.u x = star ((m.mixed c h x).h 0) := by
    change grad p (q.auxRep 0) x = star (q.trials.e.unitGrad q.res 0 (h.pair_meas 0) x)
    rw [u,star_star]
  have d : f.v x = star ((m.mixed c h x).h 1) := by
    change grad p (q.auxRep 1) x = star (q.trials.e.unitGrad q.res 1 (h.pair_meas 1) x)
    rw [r,star_star]
  have corr : (m.auxModes c h s l hl w t₀).b j x =
      (-gamma*(w j/t₀)) • star (Cross.aux (m.mixed c h x) j) :=
    mixed_row f w t₀ x _ k d j
  rw [corr,g,row]
  exact Cross.point _ v w t₀ j

#print axioms coupling
end Quadratics
end
end Bolza.Quasi.Surface
