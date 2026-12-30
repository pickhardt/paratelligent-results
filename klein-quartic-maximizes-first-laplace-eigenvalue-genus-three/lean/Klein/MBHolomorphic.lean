import MBGram
import MBDisk

/-! # One system of disk coordinates for the twelve generators

A reflected tile uses a negatively oriented orthonormal frame.
Passing between frames of opposite orientation conjugates the
Beltrami coefficient. The orientation and phase are shared by
both tangent summands.
Because the combination is real, the normalized local coefficients
combine with the same linear combination in every centered disk. -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000


open _root_.Metric

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}

structure Trivialization (μ : Measure S) extends DiskAtlas μ where
  orientation : S → Bool
  phase : S → ℂ → ℂ
  identity : ∀ x, phase x 0 = 1
  unit : ∀ x z, ‖z‖ < 1 → ‖phase x z‖ = 1

def Trivialization.factor (a : Trivialization μ) (x : S) (z : ℂ) :=
  a.phase x z * (((1-‖z‖^2)^2:ℝ):ℂ)

/-- Read the conjugate coefficient in the orientation chosen at x.
The spatial phase and density are accounted for by factor. -/
def Trivialization.read (a : Trivialization μ) (x : S) (z : ℂ) (w : ℂ) : ℂ :=
  if a.orientation x = a.orientation (a.pt x z) then conj w else w

theorem Trivialization.read_add (a : Trivialization μ) (x : S) (z w v : ℂ) :
    a.read x z (w+v) = a.read x z w + a.read x z v := by
  unfold read
  split <;> simp

theorem Trivialization.read_norm (a : Trivialization μ) (x : S) (z w : ℂ) :
    ‖a.read x z w‖ = ‖w‖ := by
  unfold read
  split <;> simp

structure Generators (a : Trivialization μ) (v : SixIndex → S → ℂ) where
  q : SixIndex → S → ℂ → ℂ
  holo : ∀ i x, DifferentiableOn ℂ (q i x) (ball 0 1)
  change : ∀ i x z, ‖z‖ < 1 → a.read x z (v i (a.pt x z)) = a.factor x z * q i x z

namespace Generators
variable {a : Trivialization μ} {v : SixIndex → S → ℂ}
  (r : Generators a v) (h : SixIndex → ℝ)
def poly (x : S) (z : ℂ) := ∑ i, h i • r.q i x z

theorem analytic (x : S) : DifferentiableOn ℂ (r.poly h x) (ball 0 1) :=
  DifferentiableOn.sum (fun i _ => (r.holo i x).const_smul (h i))

theorem expand (x : S) (z : ℂ) (hz : ‖z‖ < 1) :
    a.read x z (synth v h (a.pt x z)) = a.factor x z * r.poly h x z := by
  rw [synth,poly,mul_sum]
  have s (i : SixIndex) : a.factor x z * (h i • r.q i x z) =
      h i • a.read x z (v i (a.pt x z)) := by
    rw [r.change _ _ _ hz,mul_smul_comm]
  simp_rw [s]
  unfold Trivialization.read
  split <;> simp [*,Complex.real_smul]

end Generators

namespace Harmonic
variable {B : Type} [CompactSpace S]
  [BorelSpace S] [MeasurableSpace B] [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {c : Calculus H} {g : ℝ} {p : Physical μ ν c g}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Fields p}
  {P : Harmonic E F}

structure Atlas (P : Harmonic E F) where
  disks : Trivialization μ
  plus : Generators disks P.plus.v
  minus : Generators disks P.minus.v
  orthogonal : P.Orthonormal

namespace Atlas
variable (r : Atlas P) (h : E)

def q (x : S) (z : ℂ) := r.plus.poly (P.coord h).1 x z + r.minus.poly (P.coord h).2 x z

omit [CompactSpace S] [BorelSpace S] in
theorem transformation (x : S) {z : ℂ} (hz : ‖z‖ < 1) :
    r.disks.read x z (P.coeff h (r.disks.pt x z)) = r.disks.factor x z * r.q h x z := by
  rw [coeff,Trivialization.read_add,r.plus.expand _ x z hz,r.minus.expand _ x z hz,q,mul_add]

def differential : Differential r.disks.toDiskAtlas (P.coeff h) where
  q := r.q h
  holomorphic x := (r.plus.analytic _ x).add (r.minus.analytic _ x)
  origin x := by
    have e := r.transformation h x (z:=0) (by norm_num)
    simpa [Trivialization.read,Trivialization.factor,r.disks.center,r.disks.identity] using e.symm
  pullback x z hz := by
    have e := congrArg norm (r.transformation h x hz)
    simpa only [Trivialization.factor,Trivialization.read_norm,norm_mul,r.disks.unit x z hz,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (1-‖z‖^2)),one_mul] using e

#print axioms differential
end Atlas
end Harmonic
end
end Klein.Stability.ComplexTest
