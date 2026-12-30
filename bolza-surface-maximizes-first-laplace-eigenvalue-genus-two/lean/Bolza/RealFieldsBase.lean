import GeoTensor
import RealQuadraticOmega
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
Test smoothness at the origin of a local parameter. The two unit frames
are related by a rotation, which need only be defined pointwise. In the
local frame the coefficient of a one-form acquires one rotation and a
Beltrami coefficient acquires the conjugate square. Smoothness is imposed
on the rotated coefficients, so the measurable frame can jump.
-/
namespace Bolza.Geo
open PeriodSym.Curve
open scoped ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 1400000

structure Probe where
  point : ℂ → Point
  rotation : ℂ → ℂ
  unit : ∀ z, ‖rotation z‖ = 1

namespace Probe

def phase (p : Probe) (z : ℂ) : ℂ := conj (p.rotation z)^2

theorem unit_phase (p : Probe) (z : ℂ) : ‖p.phase z‖ = 1 := by
  simp [phase,norm_pow,p.unit]

theorem smooth_conj {f : ℂ → ℂ} (h : ContDiffAt ℝ ∞ f 0) :
    ContDiffAt ℝ ∞ (fun z => conj (f z)) 0 :=
  Complex.conjCLE.contDiff.contDiffAt.comp 0 h

def fields (S : Set Probe) : SmoothFields Point where
  scalar := {f | ∀ p ∈ S, ContDiffAt ℝ ∞ (fun z => f (p.point z)) 0}
  tensor := {ν | ∀ p ∈ S, ContDiffAt ℝ ∞ (fun z => p.phase z * ν (p.point z)) 0}
  const _ _ _ := contDiffAt_const
  add _ hf _ hg p hp := (hf p hp).add (hg p hp)
  mul _ hf _ hg p hp := (hf p hp).mul (hg p hp)
  inverse _ hf hn p hp := (hf p hp).inv (hn _)
  normSq ν hν p hp := by
    let f : ℂ → ℂ := fun z => p.phase z * ν (p.point z)
    have h : ContDiffAt ℝ ∞ f 0 := hν p hp
    have e : (fun z => f z * conj (f z)) =
        (fun z => ((‖ν (p.point z)‖ ^ 2 : ℝ) : ℂ)) := by
      funext z
      rw [Complex.mul_conj, ← Complex.sq_norm]
      simp only [f,norm_mul,unit_phase,one_mul]
    exact e ▸ h.mul (smooth_conj h)
  action f hf ν hν p hp := by
    have e : (fun z => f (p.point z) * (p.phase z * ν (p.point z))) =
        (fun z => p.phase z * (f (p.point z) * ν (p.point z))) :=
      funext fun _ => mul_left_comm _ _ _
    exact e ▸ (hf p hp).mul (hν p hp)

/-- Take every test in which the two monic holomorphic differentials
are smooth. This includes every centered local parameter with its smooth
unit frame. No converse identification of the test family with an atlas
is needed. -/
def monic (ρ : Point → ℝ) : Set Probe :=
  {p | ∀ i : Fin 2, ContDiffAt ℝ ∞
    (fun z => p.rotation z * rawOmega ρ i (p.point z)) 0}

def canonical (ρ : Point → ℝ) : SmoothFields Point := fields (monic ρ)

#print axioms fields
#print axioms canonical
end Probe
end
end Bolza.Geo
