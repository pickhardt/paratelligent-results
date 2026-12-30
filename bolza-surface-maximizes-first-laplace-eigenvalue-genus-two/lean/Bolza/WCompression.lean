import WMarking
import WModeNormRegular
import WMatrix
import WExpansion

/-! # The compression of the actual first modes

Identify the two matrix triples in the scalar comparison. This also
accounts for the different conventions for complex gradients in the
moment and energy calculations. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
namespace Quadratics
open Deformation.Expansion
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q) (s : SectorScalars q) (l : SixDisks q)
    {lam : ℝ} (hl : 0 ≤ lam)

theorem matrix_eval (v w u : First.V) :
    ((m.samples c h s l).matrix hl).eval v w u =
      ∑ i, ∑ j, ∑ k, (v i*u j*u k * M (h.firstT c b.iso) m.corrected true i j k +
                     w i*u j*u k * M (h.firstT c b.iso) m.corrected false i j k) := by
  apply First.Compression.eval_sum _ _ (M_symm (h.firstT c b.iso) m.corrected)
  · have e : M (h.firstT c b.iso) m.corrected true = fun i j k =>
        (varPair (area ν)).apply ((-Complex.I) • m.corrected i)
          (h.firstT c b.iso j) (h.firstT c b.iso k) :=
      funext fun i => funext fun j => funext fun k => M_varPair _ _ true i j k
    rw [e]
    rfl
  · rfl

theorem compression (u v w : First.V) :
    Integrable (fun x => Correct.V (Deformation.combine v w (m.row t x))
      (trialSlope q c b u x) (trialSlope q c b u x)) (area ν) ∧
    (∫ x, Correct.V (Deformation.combine v w (m.row t x))
      (trialSlope q c b u x) (trialSlope q c b u x) ∂area ν) =
      ((m.samples c h s l).matrix hl).eval v w u := by
  have e := Expansion.integral (h.firstT c b.iso) m.corrected u v w
  have eq : (fun x => Correct.V (Deformation.combine v w (m.row t x))
      (trialSlope q c b u x) (trialSlope q c b u x)) =ᵐ[area ν]
      fun x => Correct.V (Deformation.combine v w (fun i => m.corrected i x))
        (∑ i, u i • star (h.firstT c b.iso i x)) (∑ i, u i • star (h.firstT c b.iso i x)) := by
    filter_upwards [ae_all_iff.mpr (m.point_rep t),ae_all_iff.mpr (h.firstT_ae c b.iso)] with x z k
    rw [show m.row t x = fun i => m.corrected i x from funext z]
    simp only [trialSlope,k,star_star]
  exact ⟨e.1.congr eq.symm,(integral_congr_ae eq).trans
    (e.2.trans (m.matrix_eval c h s l hl v w u).symm)⟩

#print axioms matrix_eval
#print axioms compression
end Quadratics
end
end Bolza.Quasi.Surface
