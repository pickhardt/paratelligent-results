import YInputs
import ZFactor
import ZModes

/-! # A family of hyperbolic metrics in harmonic coordinates

The variational route only identifies the objective with the infimum.
The spectral route proves this identification from an ordered weak basis. -/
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

variable (a : Data E g)

theorem small (h : E) (hr : ‖h‖ ≤ 0.065) (x : Faces) :
    ‖a.use.harmonic.coeff h x‖ < 1 := by
  have k := (a.use.disks.differential h).centered (a.use.harmonic.continuous h)
    (a.use.harmonic.mass a.use.disks.orthogonal h) x
  exact lt_of_le_of_lt (k.bound (norm_nonneg h)) (by linarith only [hr])

def Patch := ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 0.065 →
    Changed.Factor a.scalar (a.use.disks.differential h)

namespace Patch
variable {a} (c : Patch a) {f : E → ℝ}

def value (h : E) (l : 0 < ‖h‖) (r : ‖h‖ ≤ 0.065) :=
  Changed.eigen a.scalar (a.use.harmonic.coeff h) (c h l r).w

def deformed (e : ∀ h l r, c.value h l r = f h) : a.use.Deformed f where
  uniformizer h l r := (c h l r).solver (a.use.harmonic.continuous h) (small a h r)
  rayleigh h l r := by
    rw [← e h l r]
    exact (c h l r).rayleigh (a.use.harmonic.continuous h) (small a h r)

def Spectrum := ∀ (h : E) (l : 0 < ‖h‖) (r : ‖h‖ ≤ 0.065),
  Changed.Modes a.scalar (a.use.harmonic.coeff h) (c h l r).w

theorem identify (b : c.Spectrum) (h : E) (l : 0 < ‖h‖) (r : ‖h‖ ≤ 0.065) :
    c.value h l r = (b h l r).levels 1 :=
  (b h l r).value (a.use.harmonic.continuous h) (small a h r) (c h l r).regular

#print axioms deformed
#print axioms identify
end Patch
end
end Klein.MetricComparison
