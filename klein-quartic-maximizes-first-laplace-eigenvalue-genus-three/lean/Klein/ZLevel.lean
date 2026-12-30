import ZPatch
import ZUnique
import ZTrial

/-! # Independence of the choice of metric and spectral resolution
For each coordinate we ask only for the existence of an area-normalized
hyperbolic metric and a spectral resolution with the stated second level. -/
namespace Klein.MetricComparison
open Stability Tiles.Triangulation Standard Standard.MirrorCut
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 48000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eig : X → ℝ} {K : X} {model : E → X} {g : ℝ}
attribute [local instance] CircuitComparison.Reference.normed CircuitComparison.Reference.inner
  SpectralSurface.Base.normed SpectralSurface.Base.inner
open QuadraticComparison (Data)

variable (a : Data E g) (h : E)

abbrev Solution := Changed.Factor a.scalar (a.use.disks.differential h)

def HasLevel (p : ℝ) : Prop :=
  ∃ c : Solution a h, ∃ b : Changed.Modes a.scalar (a.use.harmonic.coeff h) c.w,
    b.levels 1 = p

namespace HasLevel
variable {a h} {p q : ℝ}

theorem value (v : HasLevel a h p) (r : ‖h‖ ≤ 0.065) (c : Solution a h) :
    Changed.eigen a.scalar (a.use.harmonic.coeff h) c.w = p := by
  obtain ⟨d,b,e⟩ := v
  have k := c.unique d (a.use.harmonic.continuous h) (small a h r)
  subst c
  exact (b.value (a.use.harmonic.continuous h) (small a h r) d.regular).trans e

theorem unique (v : HasLevel a h p) (t : HasLevel a h q) (r : ‖h‖ ≤ 0.065) :
    p = q := by
  obtain ⟨c,_⟩ := id v
  exact (v.value r c).symm.trans (t.value r c)

theorem positive (v : HasLevel a h p) : 0 < p := by
  obtain ⟨_,b,rfl⟩ := v
  exact b.positive

end HasLevel

theorem admissible (c : Solution a h) (r : ‖h‖ ≤ 0.065) :
    0 ≤ Changed.eigen a.scalar (a.use.harmonic.coeff h) c.w :=
  Changed.eigen_nonneg a.scalar (a.use.harmonic.continuous h) (small a h r) c.regular

#print axioms HasLevel.value
#print axioms HasLevel.unique
#print axioms admissible
end
end Klein.MetricComparison
