import Bolza
import FourteenFeedback

/-! Conditional global assembly on the moduli of smooth genus-two
quintics. The spectral, trial, and projective inputs are explicit.
The chart coefficients, basis rescaling, period inverse and the
harmonic representative are constructed in the proof. -/
namespace Bolza.Geo
open PeriodSym.Curve PC
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 7500000
set_option maxRecDepth 14000

structure Comparison {ρ : Point → ℝ} (m : HyperbolicData ρ) (gap : Moduli → ℝ) where
  s : Separate
  k : BilinearLaws ρ s.hom
  t : Natural.Primitives s.hom s.paths
  ex : DeRhamExact s.hom
  u : Energy m.density
  H : SurfaceLaw
  eh : ClassicalEhresmann
  transport : TransportedPeriods s.hom
  heat : ThermalQuasimodes (gap Quintic.base.moduli)
  minGap : ∀ i, gap Quintic.base.moduli ≤ heat.lam i
  M : Moduli → ℝ
  g : Moduli → ℝ
  f : Moduli → ℝ
  spectral : ∀ x, 3.838886 ≤ gap x → Spectral (gap x) (M x) (g x) (f x)
  chart : ∀ x, 3.838886 ≤ gap x → ChartTensor.Projective x (g x) (f x) (6*M x-4)
  coeffs : TrialCoefficients (gap Quintic.base.moduli)
  trials : ∀ x r, Deformed m.density x r → 0 < r → r ≤ 0.04 → TrialData coeffs (gap x) r

namespace Comparison
variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {gap : Moduli → ℝ}
    (a : Comparison m gap)

theorem caps (x : Moduli) (h : 3.838886 ≤ gap x) :
    6*a.M x-4 < 0.00554 ∧ a.g x < 0.104 ∧ a.f x < 7.82 := by
  obtain ⟨w,v,z⟩ := concrete h (a.spectral x h)
  exact crossing w v z

def fields := UniformContours.chartFields a.s m a.k a.t a.ex a.u a.H a.eh a.transport a.chart a.caps

def inputs : Inputs Moduli Quintic.base.moduli gap where
  heat := a.heat
  minGap := a.minGap
  H := a.M
  third := a.g
  fifth := a.f
  spectral := a.spectral
  initial := a.fields.initial
  normalized := a.fields.normalized
  charts := a.fields.charts
  represents := Deformed m.density
  atZero := a.fields.atZero
  periods := a.fields.periods
  coeffs := a.coeffs
  trials := a.trials

include a

theorem stability {x : Moduli} {r : ℝ} (rep : Deformed m.density x r)
    (pos : 0 < r) (small : r ≤ 0.04) :
    gap x - gap Quintic.base.moduli ≤ -0.03456*r^2 :=
  TrialSlope.full ((a.trials x r rep pos small).rayleigh pos small
    (spectral_threshold a.heat.enclosure).le a.inputs.upperGap) pos.le small

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gap x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed m.density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gap x - gap Quintic.base.moduli ≤ -0.05887*r^2 := by
  obtain ⟨hv,hg,hf⟩ := a.caps x high
  obtain ⟨h,size,_,q,φ,real,same⟩ := UniformContours.projective a.s m a.k a.t a.ex
    a.u a.H a.eh a.transport (a.chart x high) hg hf hv
  have rep : Deformed m.density x ‖h‖ :=
    ⟨h,rfl,by linarith only [size],q,φ,real,same⟩
  have zero (e : ‖h‖ = 0) : x = Quintic.base.moduli :=
    a.fields.atZero x (e ▸ rep)
  refine ⟨‖h‖,norm_nonneg _,size,rep,zero,?_⟩
  rcases (norm_nonneg h).eq_or_lt with e|pos
  · rw [zero e.symm,← e]
    norm_num
  · have small : ‖h‖ ≤ 0.04 := by linarith only [size]
    exact TrialSlope.localized ((a.trials x ‖h‖ rep pos small).rayleigh pos small
      (spectral_threshold a.heat.enclosure).le a.inputs.upperGap) pos.le size.le

theorem near (x : Moduli) (high : 3.838886 ≤ gap x) : NearConclusion m gap x := by
  obtain ⟨_,_,size,rep,_⟩ := a.quantitative x high
  exact feedback m x high a.heat a.minGap a.coeffs (a.trials x) (a.fields.atZero x) rep size

theorem maximizer (x : Moduli) :
    gap x ≤ gap Quintic.base.moduli ∧ (gap x = gap Quintic.base.moduli ↔ x = Quintic.base.moduli) :=
  conditional_maximizer a.inputs x

#print axioms caps
#print axioms inputs
#print axioms stability
#print axioms quantitative
#print axioms near
#print axioms maximizer
end Comparison
end
end Bolza.Geo
