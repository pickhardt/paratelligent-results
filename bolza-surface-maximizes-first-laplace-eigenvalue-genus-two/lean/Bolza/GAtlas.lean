import GNear
import GRead
import GMonicPhase
import GMonicArea
import GExceptional

/-! # A global comparison from compatible uniformizations

The only identification at the center is a common family of disk
projections. Area and rotation of the frames are then determined.
On a target curve, the ordinary x-coordinate must be regular off the
branch locus. The finitely many remaining points have measure zero.
-/
namespace Bolza.Geo
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory Metric
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 630000
set_option maxRecDepth 26000

variable {ρ : Point → ℝ} {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    {m : HyperbolicData ρ} {M : UniformFamily}

structure UniformAtlases (m : HyperbolicData ρ) (M : UniformFamily) where
  j : (M Quintic.base.moduli).Y.Curve ≃ₜ Quintic.base.Curve
  cover : ∀ x z, z ∈ ball (0:ℂ) Bolza.diskRadius →
    Quintic.basePoint (j ((M Quintic.base.moduli).cover x z)) =
      m.disks.cover (Quintic.basePoint (j x)) z
  calculus : ∀ x, Quasi.Surface.Calculus (M x).ν (M x).cover
  representative : ∀ x (P : Quintic), P.moduli = x →
    ∃ η : P.Curve ≃ₜ (M x).Y.Curve,
      (∀ y : P.Curve, y ≠ none → P.f (P.xCoord y) ≠ 0 → ∃ t : ℂ, t ≠ 0 ∧
        HasDerivAt (fun z => P.xCoord (η.symm (Tube.scaled (M x).cover (η y) z))) t 0) ∧
      ∀ (φ : Quintic.base.Curve ≃ₜ P.Curve) (v : m.density.product.Q),
        (∀ z, ‖m.density.product.quadratic.bel v z‖ < 1) →
        Realizes ρ (m.density.product.quadratic.bel v) P φ →
        let r := transported ((j.trans φ).trans η) (M x).cover
        Nonempty (SmoothCharts (M Quintic.base.moduli).cover r) ∧
        Nonempty (CurvatureLaws (M Quintic.base.moduli).centered r)

namespace UniformAtlases
local notation "B" => M Quintic.base.moduli
variable (a : UniformAtlases m M)

def frames : MonicFrames (B).centered (area (B).ν) m.disks :=
  m.monicFrames (B).centered (fun x => Quintic.basePoint (a.j x))
    (monic_measure a.j (B).centered (B).charts m.disks a.cover) a.cover

theorem matched (x : Moduli) (P : Quintic) (φ : Quintic.base.Curve ≃ₜ P.Curve)
    (same : P.moduli = x) (v : m.density.product.Q)
    (small : ∀ z, ‖m.density.product.quadratic.bel v z‖ < 1)
    (real : Realizes ρ (m.density.product.quadratic.bel v) P φ) :
    Nonempty (Matched a.frames (M x) φ) := by
  obtain ⟨η,regular,ready⟩ := a.representative x P same
  obtain ⟨⟨D⟩,⟨K⟩⟩ := ready φ v small real
  refine ⟨(a.j.trans φ).trans η,D,?_,K⟩
  apply MonicFrames.reads_push m a.frames a.j (fun _ => rfl) φ η D
  letI : NoAtoms (B).ν := (B).diffuse
  letI : NoAtoms (area (B).ν) := by
    constructor
    intro z
    simp [area,Measure.smul_apply,measure_singleton]
  filter_upwards [P.ordinary_ae (area (B).ν) (a.j.trans φ) (a.j.trans φ).injective] with z hz
  exact regular _ hz.1 hz.2

variable (atlasCenter : CenterCharts (M Quintic.base.moduli) Q) (period : LocalizationInputs m M)

def comparison : ChartComparison m M Q :=
  ⟨atlasCenter,period,a.frames,a.calculus,a.matched⟩

include a atlasCenter period in
theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf M x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed m.density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf M x - gapOf M Quintic.base.moduli ≤ -0.0648*r^2 :=
  (a.comparison atlasCenter period).quantitative x high

include a atlasCenter period in
theorem near (x : Moduli) {ε : ℝ} (budget : ε ≤ 0.00000079484)
    (close : gapOf M Quintic.base.moduli - gapOf M x ≤ ε) :
    ∃ r : ℝ, Deformed m.density x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
      r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli) :=
  (a.comparison atlasCenter period).near x budget close

include a atlasCenter period in
theorem maximizer (x : Moduli) :
    gapOf M x ≤ gapOf M Quintic.base.moduli ∧
    (gapOf M x = gapOf M Quintic.base.moduli ↔ x = Quintic.base.moduli) :=
  (a.comparison atlasCenter period).maximizer x

#print axioms frames
#print axioms matched
#print axioms quantitative
#print axioms near
#print axioms maximizer
end UniformAtlases
end
end Bolza.Geo
