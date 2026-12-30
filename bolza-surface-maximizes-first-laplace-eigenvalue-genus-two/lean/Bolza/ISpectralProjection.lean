import IScalarSpectral
import IJetProjection

/-! # Spectral projection at every order

All sums over the derivative index are finite. Each scalar series is
unconditionally summable by the Hilbert basis theorem. -/
namespace Bolza.Crossing.Moment.Ladder
open MeasureTheory Filter Topology Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : Ladder μ} {d : ℝ} (b : A.Spectrum d) {f g : X → ℂ}

theorem Spectrum.real_moments (hf : A.S 0 f) (hg : A.S 0 g) (n : ℕ) :
    HasSum (fun k => product n (b.σ k) * (entry μ f g (mode b k)).re)
      ((dot μ (A.tower f n) (A.tower g n)).re - product n 0 * (entry μ f g 1).re) := by
  simpa only [Complex.reCLM_apply,Function.comp_def,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    (b.moments hf hg n).mapL Complex.reCLM

theorem Spectrum.project (hf : A.S 0 f) (hg : A.S 0 g)
    {M : Table} (adj : Adjoint M)
    (value : ∀ n, (dot μ (A.tower f n) (A.tower g n)).re = diag M n) (i : ℕ) :
    HasSum (fun k => F i (b.σ k) * (entry μ f g (mode b k)).re)
      ((factor i / 2^i)^2 * pairing M i - (entry μ f g 1).re * F i 0) := by
  have e := hasSum_sum (s := range (i+1)) (fun m _ =>
    (b.real_moments hf hg m).mul_left (weight i m))
  simp only [value,mul_sub,sum_sub_distrib] at e
  rw [adj.project,expandF i 0,mul_comm (entry μ f g 1).re,sum_mul]
  simp only [← mul_assoc,product] at e
  apply e.congr_fun
  intro k
  rw [expandF,sum_mul]

#print axioms Spectrum.project
end
end Bolza.Crossing.Moment.Ladder
