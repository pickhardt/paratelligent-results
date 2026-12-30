import NVFlux
import NCSeed
import MBCartan
import Mathlib.Analysis.InnerProductSpace.Calculus
/-! Orthogonality of infinitesimal coordinate changes to the harmonic
slice. The tensor divergence is computed in the centered disk, including
the conformal density. Only the integration law concerns the whole surface. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000

/-- Disk-frame coefficient of the traceless symmetric tensor. -/
def diskTensor (q : ℂ → ℂ) (z : ℂ) : ℂ := (1-‖z‖^2:ℝ)^2 • conj (q z)

/-- The derivative of the conformal density vanishes at the disk center. -/
theorem diskTensor_direction {q : ℂ → ℂ} (hq : DifferentiableAt ℂ q 0) (v : ℂ) :
    _root_.deriv (diskTensor q ∘ Cartan.path 0 v) 0 = conj (_root_.deriv q 0 * v) := by
  have h := (((Cartan.affine 0 v).norm_sq.const_sub 1).pow 2).smul
    (Cartan.conjDerivative hq v)
  simpa [Function.comp_def,diskTensor,Cartan.path] using h.deriv

/-- For the matrix [u,v; v,-u], divergence in the centered orthonormal
frame is half the Euclidean divergence since the metric density is 2. -/
def tensorDiv (q : ℂ → ℂ) : ℂ :=
  let dx := _root_.deriv (diskTensor q ∘ Cartan.path 0 1) 0
  let dy := _root_.deriv (diskTensor q ∘ Cartan.path 0 Complex.I) 0
  ⟨(dx.re + dy.im)/2, (dx.im - dy.re)/2⟩

theorem tensorDiv_holo {q : ℂ → ℂ} (hq : DifferentiableAt ℂ q 0) :
    tensorDiv q = 0 := by
  unfold tensorDiv
  rw [diskTensor_direction hq,diskTensor_direction hq]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] {μ : Measure S}

/-- Flux of the tensor contracted with W. The contraction of the tensor
with the full derivative of W is twice the real pairing with the strain. -/
def flux (w : Gauge.Flow) (m : ℂ) (q : ℂ → ℂ) : ℝ :=
  2 * ⟪Gauge.strain w, m⟫_ℝ + w.x * (tensorDiv q).re + w.y * (tensorDiv q).im

/-- The divergence theorem for every C¹ trace-free symmetric tensor in the
disk atlas. No holomorphicity or eigenspace condition enters this law. -/
structure TensorLaw (b : Trivialization μ) (W : S → Gauge.Flow) : Prop where
  ibp : ∀ (m : S → ℂ) (q : S → ℂ → ℂ), Continuous m →
    (∀ x, ContDiffOn ℝ 1 (q x) (_root_.Metric.ball 0 1)) →
    (∀ x z, ‖z‖ < 1 → b.read x z (m (b.pt x z)) = b.factor x z * q x z) →
    Integrable (fun x => flux (W x) (m x) (q x)) μ ∧
    (∫ x, flux (W x) (m x) (q x) ∂μ) = 0

variable {W : S → Gauge.Flow} {b : Trivialization μ}

theorem TensorLaw.holomorphic (h : TensorLaw b W)
    (m : S → ℂ) (q : S → ℂ → ℂ) (cm : Continuous m)
    (hq : ∀ x, DifferentiableOn ℂ (q x) (_root_.Metric.ball 0 1))
    (change : ∀ x z, ‖z‖ < 1 → b.read x z (m (b.pt x z)) = b.factor x z * q x z) :
    productL μ (fun x => Gauge.strain (W x)) m = 0 := by
  have reg (x : S) : ContDiffOn ℝ 1 (q x) (_root_.Metric.ball 0 1) :=
    ((hq x).contDiffOn _root_.Metric.isOpen_ball).restrict_scalars ℝ
  have div (x : S) : tensorDiv (q x) = 0 :=
    tensorDiv_holo ((hq x).differentiableAt (_root_.Metric.ball_mem_nhds _ (by norm_num)))
  have e := (h.ibp m q cm reg change).2
  simp only [flux,div,Complex.zero_re,Complex.zero_im,mul_zero,add_zero,
    integral_const_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by norm_num)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : Type} [MeasurableSpace B] {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ} {a : Triangulation H μ ν g} {d : Seed a}

theorem TensorLaw.zero (h : TensorLaw d.disks W) (z : Parts) :
    productL μ (fun x => Gauge.strain (W x)) (d.field z) = 0 := by
  apply h.holomorphic _ (fun x t => d.gp.poly z.1 x t + d.gm.poly z.2 x t) (d.continuous_field z)
  · exact fun x => (d.gp.analytic z.1 x).add (d.gm.analytic z.2 x)
  · intro x t ht
    rw [Seed.field,Trivialization.read_add,d.gp.expand _ _ _ ht,d.gm.expand _ _ _ ht,mul_add]

#print axioms TensorLaw.zero
end
end Klein.Stability.Tiles.Triangulation
