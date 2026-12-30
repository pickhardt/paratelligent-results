import FourteenProjective

/-! The chart and period fields of the global argument. One witness
of the centered model is enough to choose both sets of coefficients.
Only points meeting the spectral threshold need a representative. -/
namespace Bolza.Geo.UniformContours
open PeriodSym.Curve PC
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 6300000
set_option maxRecDepth 14000

variable {ρ : Point → ℝ} (s : Separate) (m : HyperbolicData ρ)
    (k : BilinearLaws ρ s.hom) (t : Natural.Primitives s.hom s.paths)
    (ex : DeRhamExact s.hom) (u : Energy m.density) (H : SurfaceLaw)
    (eh : ClassicalEhresmann) (W : TransportedPeriods s.hom)

structure ChartFields (gap M g f : Moduli → ℝ) where
  initial : Moduli → Box
  normalized : Moduli → Box
  charts : ∀ x, 3.838886 ≤ gap x → 6*M x-4 < 0.00554 →
    g x < 0.104 → f x < 7.82 →
    ChartEvidence (initial x) (normalized x) (g x) (f x) (6*M x-4)
  atZero : ∀ x, Deformed m.density x 0 → x = Quintic.base.moduli
  periods : ∀ x, 3.838886 ≤ gap x → (normalized x).within 0.045 0.064 0.0135 →
    PeriodData (Deformed m.density x)

def chartFields {gap M g f : Moduli → ℝ}
    (chart : ∀ x, 3.838886 ≤ gap x → ChartTensor.Projective x (g x) (f x) (6*M x-4))
    (caps : ∀ x, 3.838886 ≤ gap x → 6*M x-4 < 0.00554 ∧ g x < 0.104 ∧ f x < 7.82) :
    ChartFields m gap M g f := by
  classical
  let model := fun x h => Classical.choice (chart x h).realize
  let root := fun x h => (model x h).scale_exists
    (caps x h).2.1 (caps x h).2.2 (caps x h).1
  let empty : Box := ⟨0,0,0,le_rfl,le_rfl,le_rfl⟩
  let B := polarization s m k t W
  refine {
    initial := fun x => if h : 3.838886 ≤ gap x then (model x h).p.box else empty
    normalized := fun x => if h : 3.838886 ≤ gap x then
      ((model x h).p.normalized (root x h).choose).box else empty
    charts := ?_
    atZero := origin s m k t ex u H
    periods := ?_ }
  · intro x h _ _ _
    simp only [dif_pos h]
    exact (model x h).evidence B ((s.first m.density k t).family m.density).secondKind
      (root x h).choose_spec.1 (root x h).choose_spec.2
  · intro x h _
    exact fromCentered s m k t ex u H eh B (model x h)
      (caps x h).2.1 (caps x h).2.2 (caps x h).1

include s m k t ex u H eh W in
theorem projective {x : Moduli} {g f V : ℝ} (A : ChartTensor.Projective x g f V)
    (hg : g < 0.104) (hf : f < 7.82) (hv : V < 0.00554) :
    ∃ h : m.density.product.Q, ‖h‖ < 0.032845 ∧
      (∀ p, ‖m.density.product.quadratic.bel h p‖ < 0.01806475) ∧
      ∃ q : Quintic, ∃ φ : Quintic.base.Curve ≃ₜ q.Curve,
        Realizes ρ (m.density.product.quadratic.bel h) q φ ∧ q.moduli = x :=
  centered s m k t ex u H eh W (Classical.choice A.realize) hg hf hv

#print axioms projective
#print axioms chartFields
end
end Bolza.Geo.UniformContours
