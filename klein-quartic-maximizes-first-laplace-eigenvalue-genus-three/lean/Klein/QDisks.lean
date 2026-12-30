import QPaths
/-! Recover the one-forms on reflected charts from holomorphic immersions
into the plane quartic and a projective change of center. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2550000
set_option maxRecDepth 26000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S}
  {ν : Measure B} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {d : Trivialization μ}

open _root_.Metric
def diskChange (z t : ℂ) (s : ℝ) := (z+t*s)/(1+conj z*(t*s))
def scaleAt (z t : ℂ) := t * (1 - (‖z‖^2 : ℝ))

theorem complex_path : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
  simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one] using
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_id' (0:ℝ))

theorem change_center (z t : ℂ) :
    HasDerivAt (diskChange z t) (scaleAt z t) 0 := by
  let p := complex_path.const_mul t
  have e := (p.const_add z).div ((p.const_mul (conj z)).const_add 1) (by simp)
  have c : z * conj z = ((‖z‖^2:ℝ):ℂ) := by rw [Complex.mul_conj,Complex.sq_norm]
  simp only [Complex.ofReal_zero,mul_zero,add_zero,mul_one,one_pow,div_one] at e
  rw [scaleAt,← c,show t*(1-z*conj z) = t - z*(conj z*t) by ring]
  exact e

def facePath (b : Trivialization μ) (p : S → ℂ → Triple) (x : S) (t : ℝ) :=
  orientTriple (b.orientation x) (p x t)

structure Disks (d : Trivialization μ) where
  P : S → ℂ → Triple
  hol : ∀ x i, DifferentiableOn ℂ (fun z => P x z i) (ball 0 1)
  nonzero : ∀ x, ∀ z ∈ ball (0:ℂ) 1, P x z ≠ 0
  equation : ∀ x, ∀ z ∈ ball (0:ℂ) 1, klein (P x z) = 0
  immersed : ∀ x, ∀ z ∈ ball (0:ℂ) 1, regular (P x z) (velocity (P x) z)
  point : ∀ i, Continuous (fun x => P x 0 i)
  tangent : ∀ i, Continuous (fun x => velocity (P x) 0 i)
  orientation : Continuous d.orientation
  onto : Covers (fun x => facePath d P x 0)
  turn : S → ℂ → ℂ
  phase : ∀ x z, ‖z‖ < 1 → turn x z ^ 2 = d.phase x z
  transition : ∀ x z, ‖z‖ < 1 → ∀ᶠ t in 𝓝 (0:ℝ),
    SamePoint (orientTriple (d.orientation x) (facePath d P (d.pt x z) t))
      (P x (diskChange z (turn x z) t))

namespace Disks
variable (b : Disks d)
theorem origin : (0:ℂ) ∈ ball (0:ℂ) 1 := by simp

theorem jet (x : S) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    Tangent (b.P x z) (velocity (b.P x) z) :=
  lift_tangent isOpen_ball (b.hol x) (b.nonzero x) (b.equation x) (b.immersed x) z hz

abbrev p (x : S) := facePath d b.P x 0
def v (x : S) := orientTriple (d.orientation x) (velocity (b.P x) 0)
theorem frame (x : S) : Tangent (b.p x) (b.v x) := by
  simpa only [p,facePath,Complex.ofReal_zero,v] using turned (b.jet x origin) (d.orientation x)

theorem direction (x : S) : Velocity (facePath d b.P x) (b.v x) := by
  have q := along_curve (p:=b.P x) (z:=0) (fun i =>
    (b.hol x i).differentiableAt (isOpen_ball.mem_nhds origin)) (by simp) complex_path
  rw [one_smul] at q
  exact q.orient _
#print axioms direction
end Disks
end
end Klein.Stability.Tiles.Triangulation
