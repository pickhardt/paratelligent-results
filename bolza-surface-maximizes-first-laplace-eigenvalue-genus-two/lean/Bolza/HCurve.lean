import HBranch
import HFrames
import EighteenCurve

/-! # Canonical forms on the competitor

The chart inputs are ordinary inverse coordinates and centered lifts
at the branch values. The matrix is specified by the values of the
one-forms. No covariant jet, connection, Schwarzian, choice of sector,
or fractional transition is part of the input. -/
namespace Bolza.Crossing
open ChartTensor MeasureTheory Filter Topology
noncomputable section
attribute [local instance] Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 550000
set_option maxRecDepth 22000

variable {X : Geo.Moduli}

structure CurveInputs (M : Uniformized X) where
  b : ℂ
  c : ℂ
  l : ℂ
  e : ℂ
  fiber : M.Y.f = (Quintic.mk b c l e 0 0 0).eval
  roots : ∀ z, M.Y.f z = 0 → ‖z‖ ≤ 1
  unitRoot : ∃ z, ‖z‖ = 1 ∧ M.Y.f z = 0
  meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => M.cover x z)
  t : M.Y.Curve → ℂ
  charts : AffineCharts M.cover M.Y.f M.Y.aff t
  exchange : Exchange M.cover M.Y.f M.Y.aff
  finite : ∀ u, M.Y.f u = 0 → Ramified M.cover M.Y.f M.Y.aff (fun z => u+z^2)
  infinity : Ramified M.cover M.Y.f M.Y.aff (fun z => (z^2)⁻¹)
  forms : Fin 2 → OneForm M.centered
  A : Frame
  values : ∀ z w : ℂ, w^2 = M.Y.f z → w ≠ 0 → ∀ i,
    (forms i).value (M.Y.aff (z,w)) = t (M.Y.aff (z,w)) * (A i 0 + A i 1*z) / w
  iso : ∀ x : Pair ℂ, mass x =
    ∫ u, ‖contract (vec ((forms 0).value u) ((forms 1).value u)) id x‖^2 ∂M.ν

namespace CurveInputs
variable {M : Uniformized X} (s : CurveInputs M)

def pair := unitPair M.ν s.meas s.forms
def choices : BranchLifts M.cover M.Y.f M.Y.aff := Classical.choice s.charts.lifts
def atlas := s.choices.atlas M.centered s.exchange s.finite s.infinity

theorem isometric : Stereo.IsometricPair s.pair := by
  intro x
  simpa only [liftAt,pair,unitPair,OneForm.jet_zero] using s.iso x

theorem sectionJets (z w : ℂ) (h : w^2 = M.Y.f z) (n : w ≠ 0) :
    ∃ (Z y : ℂ → ℂ) (g : Projective.Fractional), AnalyticAt ℂ Z z ∧ deriv Z z ≠ 0 ∧
      AnalyticAt ℂ y z ∧ y z = w ∧ (∀ᶠ q in 𝓝 z, y q^2 = M.Y.f q) ∧
      g.c*s.atlas.Z z z + g.d ≠ 0 ∧ Z =ᶠ[𝓝 z] g.act ∘ s.atlas.Z z ∧
      ∀ α r, s.pair.u α r (M.Y.aff (z,w)) = s.t (M.Y.aff (z,w))^(r+1) *
        reframe s.A (quinticJets (Projective.connection Z) y) α r z := by
  obtain ⟨Z,y,a,b,d,t,u,k,m,l⟩ := s.charts z w h n
  have nz := k.trans_ne n
  have inner : Z z ∈ Metric.ball (0:ℂ) 1 := by rw [b]; exact Metric.mem_ball_self one_pos
  obtain ⟨g,r,Y⟩ := reverse_related a.continuousAt
    (s.choices.chart M.centered s.exchange a.continuousAt inner u.continuousAt nz m l)
  refine ⟨Z,y,g,a,d,u,k,m,r,Y,?_⟩
  intro i j
  rw [t]
  exact affine_jet s.forms s.A _ a b d u nz
    (read_form s.forms s.A s.charts s.values a b u nz m l) i j

theorem localJets (z w : ℂ) (h : w^2 = M.Y.f z) (n : w ≠ 0) :
    ∃ Γ y : ℂ → ℂ, AnalyticAt ℂ y z ∧ y z = w ∧
      ∀ α r, r ≤ 5 → s.pair.u α r (M.Y.aff (z,w)) =
        s.t (M.Y.aff (z,w))^(r+1) * reframe s.A (quinticJets Γ y) α r z := by
  obtain ⟨Z,y,_,_,_,u,k,_,_,_,j⟩ := s.sectionJets z w h n
  exact ⟨_,y,u,k,fun α r _ => j α r⟩
end CurveInputs
end
end Bolza.Crossing
