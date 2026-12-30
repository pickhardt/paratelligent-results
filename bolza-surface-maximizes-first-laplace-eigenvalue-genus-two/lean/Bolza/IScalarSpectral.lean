import ILadderMoment
import RealL2Base
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The scalar spectral theorem supplies every mixed moment

Use the complete Hilbert basis only at weight zero. The scalar expansion
is supplied by real Parseval with the constant separated. Eigenvalues
after the constant are listed with multiplicity. -/
namespace Bolza.Crossing.Moment
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem dot_ae {u v : Lp ℂ 2 μ} {f g : X → ℂ}
    (hf : (u : X → ℂ) =ᵐ[μ] f) (hg : (v : X → ℂ) =ᵐ[μ] g) :
    ⟪v,u⟫_ℂ = dot μ f g := by
  rw [Geo.RealL2.metric,dot]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy,Complex.star_def,mul_comm]

namespace Ladder
variable {A : Ladder μ} {d : ℝ}

def entry (μ : Measure X) (f g u : X → ℂ) : ℂ := dot μ f u * dot μ u g

structure Spectrum (A : Ladder μ) (d : ℝ) where
  σ : ℕ → ℝ
  ψ : ℕ → X → ℝ
  expansion : ∀ {f g : X → ℂ}, MemLp f 2 μ → MemLp g 2 μ →
    HasSum (fun i => entry μ f g (fun x => (ψ i x : ℂ))) (dot μ f g - entry μ f g 1)
  constant : A.Eigen 0 1
  eigen : ∀ k, A.Eigen (σ k) (fun x => (ψ k x : ℂ))
  first : σ 0 = d
  sorted : Monotone σ
  unbounded : Tendsto σ atTop atTop

variable [IsFiniteMeasure μ] (b : A.Spectrum d) {f g : X → ℂ}

theorem l2 (hf : A.S 0 f) : MemLp f 2 μ :=
  (A.bounded _ _ hf).mono_exponent le_top

def mode (b : A.Spectrum d) (k : ℕ) (x : X) : ℂ := b.ψ k x

include b in
theorem Spectrum.parseval (hf : A.S 0 f) (hg : A.S 0 g) :
    HasSum (fun k => entry μ f g (mode b k)) (dot μ f g - entry μ f g 1) :=
  b.expansion (l2 hf) (l2 hg)

include b in
theorem Spectrum.moments (hf : A.S 0 f) (hg : A.S 0 g) (n : ℕ) :
    HasSum (fun k => (product n (b.σ k) : ℂ) * entry μ f g (mode b k))
      (dot μ (A.tower f n) (A.tower g n) - (product n 0 : ℂ) * entry μ f g 1) := by
  have e := b.parseval (smooth_descend n (smooth_tower hf n)) hg
  rw [transfer hg _ (smooth_tower hf n),entry,b.constant.scalar hf,mul_assoc] at e
  apply e.congr_fun
  intro k
  unfold entry mode
  rw [(b.eigen k).scalar hf,mul_assoc]

#print axioms Spectrum.moments
end Ladder
end
end Bolza.Crossing.Moment
