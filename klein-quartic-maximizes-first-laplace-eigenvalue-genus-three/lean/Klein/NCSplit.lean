import PCSeed
import NCGauge
import NZSpan
import NVPairing

/-! The tensor splitting is expressed in both diagonal entries and the
off-diagonal entry. Taking the trace gives a divergence-free vector field.
The dimension bound is applied to the full space of disk-holomorphic
coefficients, before choosing a basis. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

namespace Tiles.Triangulation
open Atlas
variable (a : Triangulation H μ ν g)

open ComplexTest
variable [TopologicalSpace S] {σ : Slides}

open Gauge
variable [CompactSpace S] [BorelSpace S]

def divW (w : Flow) : ℂ := ((w.xx+w.yy : ℝ) : ℂ)

/-- Data of a horizontal plus Lie derivative splitting of a traceless
metric velocity. Integration by parts is stated for general smooth jets. -/
structure Splitting (d : Seed a) (m : S → ℂ) where
  u : S → ℂ
  harmonic : u ∈ harmonicSpace d.disks
  W : S → Flow
  diagonal : ∀ᵐ x ∂μ, (m x).re = (u x).re + (W x).xx ∧
    -(m x).re = -(u x).re + (W x).yy
  mixed : ∀ᵐ x ∂μ, 2 * (m x).im = 2 * (u x).im + (W x).xy + (W x).yx
  integrable : Integrable (fun x => strain (W x)) μ
  smooth : (S → Gauge.Jet) → Prop
  component : ∀ z, d.frame.vectors.smooth z → ∀ i, smooth (a.jet z i)
  star : ∀ {f}, smooth f → smooth (fun x => (f x).star)
  green : ∀ {f k}, smooth f → smooth k → Vanishes μ (fun x => Gauge.green (W x) (f x) (k x))
  grad : ∀ {f k}, smooth f → smooth k → Vanishes μ (fun x =>
    driftGrad (W x) (f x) (k x) + divW (W x) * ((f x).u * (k x).u + (f x).v * (k x).v))
  val : ∀ {f k}, smooth f → smooth k → Vanishes μ (fun x =>
    driftVal (W x) (f x) (k x) + divW (W x) * ((f x).f * (k x).f))
  tensor : TensorLaw d.disks W

namespace Splitting
variable {a} {d : Seed a} {m : S → ℂ} (q : Splitting a d m)
omit [CompactSpace S] [BorelSpace S] in
theorem div : ∀ᵐ x ∂μ, (q.W x).xx + (q.W x).yy = 0 := by
  filter_upwards [q.diagonal] with x hx
  linarith only [hx.1,hx.2]

omit [CompactSpace S] [BorelSpace S] in
theorem discard (f k : S → ℂ) (z : Vanishes μ (fun x => f x + divW (q.W x) * k x)) :
    Vanishes μ f := by
  have e : (fun x => f x + divW (q.W x) * k x) =ᵐ[μ] f := by
    filter_upwards [q.div] with x hx
    simp only [divW,hx,Complex.ofReal_zero,zero_mul,add_zero]
  exact ⟨z.1.congr e,(integral_congr_ae e.symm).trans z.2⟩

def law : IBP μ q.smooth q.W where
  div := q.div
  star := q.star
  greenLaw := q.green
  gradLaw {f k} hf hk := q.discard _ (fun x => (f x).u * (k x).u + (f x).v * (k x).v)
    (q.grad hf hk)
  valLaw {f k} hf hk := q.discard _ (fun x => (f x).f * (k x).f) (q.val hf hk)

variable (c : CanonicalBasis a d.disks)
include c in
theorem basis : ∃ y, d.field y = q.u := by
  letI := c.finite
  exact d.span _ c.dimension d.mem q.harmonic

def gauge (c : CanonicalBasis a d.disks) : d.GaugeData m where
  y := (q.basis c).choose
  W := q.W
  split := by
    filter_upwards [q.diagonal,q.mixed] with x dx mx
    rw [(q.basis c).choose_spec]
    apply Complex.ext
    · simp only [Complex.add_re,strain]
      linarith only [dx.1,dx.2]
    · simp only [Complex.add_im,strain]
      linarith only [mx]
  integrable := q.integrable
  smooth := q.smooth
  component := q.component
  law := q.law

#print axioms gauge
end Splitting
end Tiles.Triangulation
end
end Klein.Stability
