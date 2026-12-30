import FrameCoframe
import FrameRotation

/-! The density is tested in the two holomorphic trivializations of the
cotangent bundle. Length in the nonvanishing coframe is a local scalar.
No regularity is imposed on the rotations of the measurable frame. -/
namespace Bolza.Geo
open PeriodSym.Curve ChartFrame Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

def ChartFrame.value (ρ : Point → ℝ) (g : CurveGerm) (z : ℂ) :=
  rawOmega ρ (index g.reciprocal) (g.point z)

def FrameMetric (ρ : Point → ℝ) : Prop :=
  ∀ g : CurveGerm, ContDiffAt ℝ ∞ (fun z => (‖value ρ g z‖ : ℂ)) g.t

def ChartTensor (ρ : Point → ℝ) (c : Point → ℂ) : Prop :=
  ∀ g : CurveGerm, ContDiffAt ℝ ∞
    (fun z => (value ρ g z / conj (value ρ g z)) * c (g.point z)) g.t

namespace ChartFrame
variable {ρ : Point → ℝ}

theorem value_ne (d : Density ρ) (g : CurveGerm) :
    ∀ᶠ z in 𝓝 g.t, value ρ g z ≠ 0 := by
  filter_upwards [coords g] with z hz
  exact nonzero d hz

def probe (ρ : Point → ℝ) (g : CurveGerm) : Probe where
  point z := g.point (z+g.t)
  rotation z := align (value ρ g (z+g.t))
  unit _ := unit _

theorem admissible (m : FrameMetric ρ) (g : CurveGerm) : probe ρ g ∈ Probe.monic ρ := by
  intro i
  apply (center g.t (fun z => align (value ρ g z) * rawOmega ρ i (g.point z))).mpr
  have h : i = index g.reciprocal ∨ i = other g.reciprocal := by
    cases g.reciprocal <;> fin_cases i <;> decide
  rcases h with h|h
  · subst i
    exact (m g).congr_of_eventuallyEq (Eventually.of_forall (fun z => reframe (value ρ g z)))
  · subst i
    have d : ContDiffAt ℝ ∞ g.x g.t := g.analytic_x.contDiffAt.restrict_scalars ℝ
    apply (d.mul (m g)).congr_of_eventuallyEq
    filter_upwards [coords g] with z hz
    change align (value ρ g z) * rawOmega ρ (other g.reciprocal) (g.point z) =
      g.x z * (‖value ρ g z‖ : ℂ)
    rw [ratio ρ hz,mul_left_comm,← reframe (value ρ g z)]
    rfl

theorem scalar (m : FrameMetric ρ) {a : Point → ℂ} (h : a ∈ (Probe.canonical ρ).scalar) :
    a ∈ functions := by
  intro g
  exact (center g.t (fun z => a (g.point z))).mp (h _ (admissible m g))

theorem tensor (m : FrameMetric ρ) (d : Density ρ) {c : Point → ℂ}
    (h : c ∈ (Probe.canonical ρ).tensor) : ChartTensor ρ c := by
  intro g
  have e := (center g.t (fun z => conj (align (value ρ g z))^2 * c (g.point z))).mp
    (h _ (admissible m g))
  apply e.congr_of_eventuallyEq
  filter_upwards [value_ne d g] with z hz
  exact congrArg (fun w => w * c (g.point z)) (phase hz).symm

#print axioms admissible
#print axioms scalar
#print axioms tensor
end ChartFrame
end
end Bolza.Geo
