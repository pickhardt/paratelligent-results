import SeventeenSystole
import SixteenCurve

/-! # From the geometry of a quintic to the radial comparison

A representative carries its measure and disk projections. Both
spectral gap and systole are defined from those objects. The positive
spectrum in the crossing formulas starts at that same variational gap.
No numerical length or injectivity threshold enters the data. -/
namespace Bolza.Crossing
open MeasureTheory ChartTensor
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000

structure Uniformized (X : Geo.Moduli) where
  Y : Geo.Quintic
  surface : Y.moduli = X
  ν : Measure Y.Curve
  prob : IsProbabilityMeasure ν
  cover : Y.Curve → ℂ → Y.Curve
  centered : Tube.Centered cover
  charts : ∀ x, Disk.Chart ν (cover x)

namespace Uniformized
variable {X : Geo.Moduli} (M : Uniformized X)

def gap := Tube.firstGap M.ν M.cover
def sys := Tube.systole M.cover

/-- Hyperbolic area gives zero mass to points, including branch points. -/
theorem diffuse : NoAtoms M.ν := by
  constructor
  intro x
  have h := (M.charts x).area {0} (measurableSet_singleton 0)
    (Set.singleton_subset_iff.mpr (Metric.mem_ball_self one_pos)) (Set.injOn_singleton _ _)
  rw [Set.image_singleton, M.centered.center] at h
  simpa using h

/-- The real infimum convention for the empty set cannot certify a positive gap. -/
theorem test_exists (high : 0 < M.gap) :
    (Tube.testValues M.ν (Tube.scaled M.cover)).Nonempty := by
  by_contra e
  rw [gap, Tube.firstGap, Set.not_nonempty_iff_eq_empty.mp e, Real.sInf_empty] at high
  exact lt_irrefl _ high

theorem systole (high : 3.838878 ≤ M.gap) : 2.745426 < M.sys := by
  letI := M.prob
  exact (M.centered.lower M.charts high).2

theorem injective (high : 3.838878 ≤ M.gap) (x : M.Y.Curve) :
    Set.InjOn (M.cover x) (Disk.patch 0.3547) := by
  letI := M.prob
  exact M.centered.injective M.charts high x

end Uniformized

variable {X : Geo.Moduli}

structure SpectralForms (M : Uniformized X) where
  b : ℂ
  c : ℂ
  l : ℂ
  e : ℂ
  fiber : M.Y.f = (Quintic.mk b c l e 0 0 0).eval
  roots : ∀ z, M.Y.f z = 0 → ‖z‖ ≤ 1
  unitRoot : ∃ z, ‖z‖ = 1 ∧ M.Y.f z = 0
  P : JetPair M.ν
  frames : Disk.Frames P M.cover
  unitFrame : ∀ j x, P.w j x = 1
  normalized : ∀ α, (∫ x, ‖P.u α 0 x‖ ^ 2 ∂M.ν) = 1
  expansion : Expansion P M.gap
  area : AreaLaw P
  A : Frame
  C : Change
  compatible : Compatible A C
  norm : ∀ x : Pair ℂ, mass (C x) =
    (∫ z : ℂ, ‖x false + x true*z‖^2 / ‖M.Y.f z‖)/(2*Real.pi)
  T : Polynomial ℂ
  degree : T.natDegree ≤ 8
  infinity : T.coeff 8 = (3/8:ℂ)
  finite : ∀ x, M.Y.f x = 0 → T.eval x = (3/8:ℂ) * (deriv M.Y.f x)^2
  jets : LocalJets P A T

namespace SpectralForms
variable {M : Uniformized X} (a : SpectralForms M)

def surface : Surface X M.gap :=
  ⟨M.Y,M.surface,a.b,a.c,a.l,a.e,a.fiber,a.roots,a.unitRoot,M.ν,M.prob,
    M.diffuse,a.P,a.unitFrame,a.normalized,a.expansion,a.area,a.A,a.C,a.compatible,
    a.norm,a.T,a.degree,a.infinity,a.finite,a.jets⟩

def radial (high : 3.838878 ≤ M.gap) (x : M.Y.Curve) : RadialData a.P x :=
  a.frames.radial x (M.injective high x)

def localData (high : 3.838886 ≤ M.gap) : LocalData X M.gap :=
  ⟨a.surface, a.radial (TubeData.threshold high)⟩

theorem sharp (high : 3.838886 ≤ M.gap) :
    2.745426 < M.sys ∧
    (∫ x, (a.P.U x-2)^2 ∂M.ν) < 0.005526739 ∧
    (a.P.third/0.102803)^2 + (a.P.fifth/7.809937)^2 < 1 ∧
    ∀ x, 1.60746 < a.P.U x ∧
      (a.radial (TubeData.threshold high) x).b < 8.71455 ∧ a.P.rho x < 2.71066 :=
  ⟨M.systole (TubeData.threshold high), (a.localData high).sharp high⟩

#print axioms Uniformized.diffuse
#print axioms Uniformized.test_exists
#print axioms Uniformized.systole
#print axioms Uniformized.injective
#print axioms radial
#print axioms sharp
end SpectralForms
end
end Bolza.Crossing
