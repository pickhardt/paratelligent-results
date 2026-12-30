import IScalarSpectral
import IRealParseval

/-! # Complex Parseval from the real scalar spectrum

Pair the real and imaginary parts separately in probability area.
The Hermitian product is linear in its first argument. Its imaginary
part is therefore the imaginary-real pairing minus the real-imaginary
pairing. The same order applies to the constant mode.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Crossing.Moment
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

namespace ComplexPairing

private def pair (x y : ℝ) : ℂ := (x:ℂ) + (y:ℂ) * Complex.I

private theorem paired_sum {a b : ℕ → ℝ} {x y : ℝ}
    (h : HasSum a x) (k : HasSum b y) :
    HasSum (fun i => pair (a i) (b i)) (pair x y) :=
  (Complex.hasSum_ofReal.mpr h).add ((Complex.hasSum_ofReal.mpr k).mul_right Complex.I)

variable {X : Type} [MeasurableSpace X] {ν : Measure X} {f g : X → ℂ}

private theorem integrate (F : X → ℂ) {u v : X → ℝ} (a : Integrable u ν) (b : Integrable v ν)
    (k : ∀ x, F x = pair (u x) (v x)) :
    (∫ x, F x ∂ν) = pair (∫ x, u x ∂ν) (∫ x, v x ∂ν) := by
  simp only [k]
  unfold pair
  have U : Integrable (fun x => (u x : ℂ)) ν := a.ofReal
  have V : Integrable (fun x => (v x : ℂ) * Complex.I) ν := b.ofReal.mul_const Complex.I
  rw [integral_add U V,integral_mul_const,
    integral_complex_ofReal,integral_complex_ofReal]

private theorem dot_parts (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    dot ν f g =
      pair ((∫ x, (f x).re * (g x).re ∂ν) + (∫ x, (f x).im * (g x).im ∂ν))
        ((∫ x, (f x).im * (g x).re ∂ν) - (∫ x, (f x).re * (g x).im ∂ν)) := by
  have a : MemLp (fun x => (f x).re) 2 ν := hf.re
  have b : MemLp (fun x => (f x).im) 2 ν := hf.im
  have c : MemLp (fun x => (g x).re) 2 ν := hg.re
  have d : MemLp (fun x => (g x).im) 2 ν := hg.im
  have r : Integrable (fun x => (f x).re * (g x).re) ν := a.integrable_mul c
  have i : Integrable (fun x => (f x).im * (g x).im) ν := b.integrable_mul d
  have s : Integrable (fun x => (f x).im * (g x).re) ν := b.integrable_mul c
  have t : Integrable (fun x => (f x).re * (g x).im) ν := a.integrable_mul d
  rw [← integral_add r i,← integral_sub s t]
  apply integrate _ (r.add i) (s.sub t)
  intro z
  apply Complex.ext <;> simp [pair,Complex.star_def,Complex.mul_re,Complex.mul_im]
  ring

private theorem mode_parts (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    {u : X → ℝ} (m : MemLp u 2 ν) :
    Ladder.entry ν f g (fun x => (u x : ℂ)) =
      pair ((∫ x, (f x).re * u x ∂ν) * (∫ x, (g x).re * u x ∂ν) +
            (∫ x, (f x).im * u x ∂ν) * (∫ x, (g x).im * u x ∂ν))
           ((∫ x, (f x).im * u x ∂ν) * (∫ x, (g x).re * u x ∂ν) -
            (∫ x, (f x).re * u x ∂ν) * (∫ x, (g x).im * u x ∂ν)) := by
  have a : MemLp (fun x => (f x).re) 2 ν := hf.re
  have b : MemLp (fun x => (f x).im) 2 ν := hf.im
  have c : MemLp (fun x => (g x).re) 2 ν := hg.re
  have d : MemLp (fun x => (g x).im) 2 ν := hg.im
  have L := integrate (fun x => f x * star (u x : ℂ))
    (a.integrable_mul m) (b.integrable_mul m) (by
      intro z
      apply Complex.ext <;> simp [pair,Complex.star_def,Complex.mul_re,Complex.mul_im])
  have R := integrate (fun x => (u x : ℂ) * star (g x))
    (c.integrable_mul m) (d.integrable_mul m).neg (by
      intro z
      apply Complex.ext <;> simp [pair,Complex.star_def,Complex.mul_re,Complex.mul_im,mul_comm])
  unfold Ladder.entry dot
  rw [L,R]
  simp only [Pi.mul_apply,Pi.neg_apply,integral_neg]
  apply Complex.ext <;> simp [pair,Complex.mul_re,Complex.mul_im]
  ring

theorem assemble [IsProbabilityMeasure ν] (u : ℕ → X → ℝ) (m : ∀ i, MemLp (u i) 2 ν)
    (real : ∀ {a b : X → ℝ}, MemLp a 2 ν → MemLp b 2 ν →
      HasSum (fun i => (∫ x, a x * u i x ∂ν) * (∫ x, b x * u i x ∂ν))
        ((∫ x, a x * b x ∂ν) - (∫ x, a x ∂ν) * (∫ x, b x ∂ν)))
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    HasSum (fun i => Ladder.entry ν f g (fun x => (u i x : ℂ)))
      (dot ν f g - Ladder.entry ν f g 1) := by
  have a : MemLp (fun x => (f x).re) 2 ν := hf.re
  have b : MemLp (fun x => (f x).im) 2 ν := hf.im
  have c : MemLp (fun x => (g x).re) 2 ν := hg.re
  have d : MemLp (fun x => (g x).im) 2 ν := hg.im
  have k := paired_sum ((real a c).add (real b d)) ((real b c).sub (real a d))
  have one := mode_parts hf hg (memLp_const (1:ℝ))
  simp only [Complex.ofReal_one,mul_one] at one
  rw [dot_parts hf hg,show (1:X → ℂ) = (fun _ => (1:ℂ)) from rfl,one]
  have sub (x y z w : ℝ) : pair x y - pair z w = pair (x-z) (y-w) := by
    unfold pair
    push_cast
    ring
  rw [sub]
  have plus (x y z w : ℝ) : x+y-(z+w) = (x-z)+(y-w) := by ring
  have minus (x y z w : ℝ) : x-y-(z-w) = (x-z)-(y-w) := by ring
  rw [plus,minus]
  apply k.congr_fun
  intro i
  exact mode_parts hf hg (m i)

#print axioms assemble
end ComplexPairing

/-- The real orthonormal spectrum resolves the complex Hermitian pairing,
with the probability-area mean removed. -/
theorem SpectralData.complex_parseval {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {p : X → ℂ → X} (b : SpectralData (area ν) p) {f g : X → ℂ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    HasSum (fun i => Ladder.entry ν f g
      (fun x => ((Real.sqrt (4*Real.pi) * b.φ i x : ℝ) : ℂ)))
      (dot ν f g - Ladder.entry ν f g 1) :=
  ComplexPairing.assemble (fun i x => Real.sqrt (4*Real.pi) * b.φ i x) b.mode_mem
    (fun h k => b.real_parseval h k) hf hg

#print axioms SpectralData.complex_parseval
end
end Bolza.Quasi.Surface
