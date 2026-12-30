import GSpectral
import NineteenData

/-! # The global comparison with one central model

The localization vector is the input to the marked comparison. The
coordinate change preserves its norm and all spectral data come from
the chosen representative of the central curve.
-/
namespace Bolza.Geo
open PeriodSym.Curve PC Quasi Quasi.Surface MeasureTheory
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 8700000
set_option synthInstance.maxHeartbeats 680000
set_option maxRecDepth 26000

variable {ρ : Point → ℝ} {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

structure CenterCharts (B : Crossing.Uniformized Quintic.base.moduli) (Q : Type)
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] where
  q : Realization B.ν B.cover B.charts
  b : MirrorGerm B.cover q.orbit.mirrors
  h : Patches q
  a : Quadratics.ChartData q b B.centered Q
  sectors : SectorScalars q
  disks : SixDisks q
  mean : SphericalMean B.cover (q.res.lam 0)
  sob : Green.SobolevEstimate (area B.ν) B.cover

structure Matched {B : Crossing.Uniformized Quintic.base.moduli} {δ : MonicDisks ρ}
    (k : MonicFrames B.centered (area B.ν) δ) {x : Moduli} (T : Crossing.Uniformized x)
    {P : Quintic} (φ : Quintic.base.Curve ≃ₜ P.Curve) where
  e : B.Y.Curve ≃ₜ T.Y.Curve
  D : SmoothCharts B.cover (transported e T.cover)
  read : k.ReadsPush φ D
  curvature : CurvatureLaws B.centered (transported e T.cover)

structure LocalizationInputs (m : HyperbolicData ρ) (M : UniformFamily) where
  s : Separate
  k : BilinearLaws ρ s.hom
  t : Natural.Primitives s.hom s.paths
  ex : DeRhamExact s.hom
  u : Energy m.density
  H : SurfaceLaw
  eh : ClassicalEhresmann
  transport : TransportedPeriods s.hom
  data : ∀ x, 3.838886 ≤ gapOf M x → Crossing.CurveForms (M x)

variable {m : HyperbolicData ρ} {M : UniformFamily}
local notation "B" => M Quintic.base.moduli

structure ChartComparison (m : HyperbolicData ρ) (M : UniformFamily) (Q : Type)
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] where
  center : CenterCharts (M Quintic.base.moduli) Q
  period : LocalizationInputs m M
  frames : MonicFrames (M Quintic.base.moduli).centered (area (M Quintic.base.moduli).ν) m.disks
  calculus : ∀ x, Quasi.Surface.Calculus (M x).ν (M x).cover
  identify : ∀ x (P : Quintic) (φ : Quintic.base.Curve ≃ₜ P.Curve), P.moduli = x →
    ∀ v : m.density.product.Q, (∀ z, ‖m.density.product.quadratic.bel v z‖ < 1) →
      Realizes ρ (m.density.product.quadratic.bel v) P φ → Nonempty (Matched frames (M x) φ)

namespace ChartComparison
variable (a : ChartComparison m M Q)
include a

theorem enclosure : 3.838886 ≤ gapOf M Quintic.base.moduli ∧
    gapOf M Quintic.base.moduli ≤ 3.838889 := a.center.q.enclosure (B).centered

theorem tight : |gapOf M Quintic.base.moduli - Bolza.center| ≤ 0.000000464 :=
  a.center.q.tight (B).centered

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf M x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed m.density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf M x - gapOf M Quintic.base.moduli ≤ -0.0648*r^2 := by
  obtain ⟨f⟩ := (a.period.data x high).forms
  obtain ⟨h,size,cap,q,φ,real,same⟩ := UniformContours.from_uniformized
    a.period.s m a.period.k a.period.t a.period.ex a.period.u a.period.H a.period.eh a.period.transport f high
  have rep : Deformed m.density x ‖h‖ :=
    ⟨h,rfl,by linarith only [size],q,φ,real,same⟩
  have zero (e : ‖h‖ = 0) : x = Quintic.base.moduli :=
    UniformContours.origin a.period.s m a.period.k a.period.t a.period.ex a.period.u a.period.H x (e ▸ rep)
  refine ⟨‖h‖,norm_nonneg _,size,rep,zero,?_⟩
  rcases (norm_nonneg h).eq_or_lt with e|pos
  · rw [zero e.symm,← e]
    norm_num
  · have small (z : Point) : ‖m.density.product.quadratic.bel h z‖ < 1 := (cap z).trans (by norm_num)
    obtain ⟨g⟩ := a.identify x q φ same h small real
    let z := a.center
    exact z.a.monic_drop z.h z.sectors z.disks g.e (M x).centered (M x).charts
      (a.calculus x) g.curvature z.mean z.sob a.frames m.density.product φ
      g.D g.read h small real pos size.le

theorem maximizer (x : Moduli) :
    gapOf M x ≤ gapOf M Quintic.base.moduli ∧
    (gapOf M x = gapOf M Quintic.base.moduli ↔ x = Quintic.base.moduli) := by
  have strict (ne : x ≠ Quintic.base.moduli) : gapOf M x < gapOf M Quintic.base.moduli := by
    rcases lt_or_ge (gapOf M x) 3.838886 with low|high
    · exact low.trans_le a.enclosure.1
    obtain ⟨r,_,_,_,zero,h⟩ := a.quantitative x high
    have nz : r ≠ 0 := fun e => ne (zero e)
    linarith only [h,sq_pos_of_ne_zero nz]
  by_cases h : x = Quintic.base.moduli
  · simp [h]
  exact ⟨(strict h).le,⟨fun eq => False.elim ((strict h).ne eq),fun e => congrArg (gapOf M) e⟩⟩

#print axioms quantitative
#print axioms maximizer
end ChartComparison
end
end Bolza.Geo
