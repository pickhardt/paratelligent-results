import HCentral
import HForms
import HContraction

/-! # Global comparison with the central trials and the competitor jets constructed -/
namespace Bolza.Geo
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 680000
set_option maxRecDepth 28000

variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {M : UniformFamily}

structure PeriodGeometry (m : HyperbolicData ρ) (M : UniformFamily) where
  s : Separate
  k : BilinearLaws ρ s.hom
  t : Natural.Primitives s.hom s.paths
  ex : DeRhamExact s.hom
  u : Energy m.density
  H : SurfaceLaw
  eh : ClassicalEhresmann
  transport : TransportedPeriods s.hom
  curve : ∀ x, 3.838886 ≤ gapOf M x → Crossing.CurveInputs (M x)

structure PeriodInputs (m : HyperbolicData ρ) (M : UniformFamily) extends PeriodGeometry m M where
  spectral : ∀ x (h : 3.838886 ≤ gapOf M x), Crossing.Expansion (curve x h).pair (M x).gap

def PeriodInputs.localization (l : PeriodInputs m M) : LocalizationInputs m M :=
  ⟨l.s,l.k,l.t,l.ex,l.u,l.H,l.eh,l.transport,fun x h => (l.curve x h).toCurveForms (l.spectral x h)⟩

def PeriodGeometry.fromBlocks (g : PeriodGeometry m M)
    (cross : ∀ x (h : 3.838886 ≤ gapOf M x), Crossing.Contractions (g.curve x h).pair (M x).gap) :
    PeriodInputs m M :=
  ⟨g,fun x h => (cross x h).expansion⟩

namespace UniformAtlases
variable (a : UniformAtlases m M) (s : CenterInputs (M Quintic.base.moduli))
    (l : PeriodInputs m M)
include a s l

theorem octagon_quantitative (x : Moduli) (high : 3.838886 ≤ gapOf M x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed m.density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf M x - gapOf M Quintic.base.moduli ≤ -0.0648*r^2 :=
  a.quantitative (a.centerCharts s) l.localization x high

theorem octagon_near (x : Moduli) {ε : ℝ} (budget : ε ≤ 0.00000079484)
    (close : gapOf M Quintic.base.moduli - gapOf M x ≤ ε) :
    ∃ r : ℝ, Deformed m.density x r ∧ 0 ≤ r ∧ r < 0.032845 ∧
      r ≤ Real.sqrt (ε/0.0648) ∧ (r = 0 ↔ x = Quintic.base.moduli) :=
  a.near (a.centerCharts s) l.localization x budget close

theorem octagon_maximizer (x : Moduli) :
    gapOf M x ≤ gapOf M Quintic.base.moduli ∧
    (gapOf M x = gapOf M Quintic.base.moduli ↔ x = Quintic.base.moduli) :=
  a.maximizer (a.centerCharts s) l.localization x

omit l in
theorem octagon_maximizer_of_blocks (g : PeriodGeometry m M)
    (cross : ∀ x (h : 3.838886 ≤ gapOf M x), Crossing.Contractions (g.curve x h).pair (M x).gap)
    (x : Moduli) :
    gapOf M x ≤ gapOf M Quintic.base.moduli ∧
    (gapOf M x = gapOf M Quintic.base.moduli ↔ x = Quintic.base.moduli) :=
  a.octagon_maximizer s (g.fromBlocks cross) x

#print axioms octagon_maximizer_of_blocks
#print axioms octagon_maximizer
#print axioms octagon_quantitative
#print axioms octagon_near
end UniformAtlases
end
end Bolza.Geo
