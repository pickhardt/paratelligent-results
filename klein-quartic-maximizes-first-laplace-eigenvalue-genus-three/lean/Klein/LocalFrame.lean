import LocalEnergy
import LocalCosine

namespace Klein
open Finset
set_option maxHeartbeats 2000000

/-- Spectral coordinates of B = D*D. The pairing identity is the scalar
consequence of Schur's lemma and Wolpert's cosine formula. -/
structure FrameSpectrum (t : ℝ) (y : ℕ → ℝ) where
  beta : ℕ → ℝ
  component : ℕ → ℝ
  trace : ℝ
  cosine : ℝ
  angle : 0.529 ≤ cosine
  collar : trace ≤ 21*2.601
  nonneg : ∀ i ∈ range 12, 0 ≤ beta i
  pair : ∀ i ∈ range 12, beta i * (trace/6 - beta i) = 56*cosine^2
  coordinates : t^2 = ∑ i ∈ range 12, (component i)^2
  lengths : (∑ i ∈ range 21, (y i)^2) = ∑ i ∈ range 12, beta i*(component i)^2

theorem FrameSpectrum.bound {t : ℝ} {y : ℕ → ℝ} (s : FrameSpectrum t y) :
    2.30*t^2 ≤ ∑ i ∈ range 21, (y i)^2 := by
  rw [s.coordinates,← scaleSum,s.lengths]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_contra! h
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.529) s.angle 2
  linarith only [p,s.pair i hi,mul_le_mul_of_nonneg_left s.collar (s.nonneg i hi),
    sq_nonneg (s.beta i-2.30),h]

/-- Trial-curve inequalities in terms of the conformal correction and
integrals X², Y² on the 21 cores. The annular argument uses both the
single-core Fourier bound and the invariant trace bound. -/
structure LengthComparison (t : ℝ) (len : ℕ → ℝ) (L : ℝ) where
  y : ℕ → ℝ
  r : ℕ → ℝ
  preimage : ℕ → ℝ
  image : ∀ i ∈ range 21, y i = ∑ j ∈ range 21, (Darts.cosineEntry i j : ℝ)*preimage j
  spectrum : FrameSpectrum t y
  z : ConformalData t (0.51*t) L
  X2 : ℝ
  Y2 : ℝ
  perCore : ℕ → ℝ
  nonnegX : 0 ≤ X2
  nonnegY : 0 ≤ Y2
  perCorePos : ∀ i ∈ range 21, 0 ≤ perCore i
  invariant : X2+Y2 ≤ 21*L*0.51^2/6*t^2
  realPart : (∑ i ∈ range 21, (y i)^2) ≤ L*X2
  fourier : ∀ i ∈ range 21, perCore i ≤ 0.665*t^2
  length : ∀ i ∈ range 21, len i ≤ L + y i + r i
  pos : ∀ i ∈ range 21, 0 ≤ r i
  single : ∀ i ∈ range 21, r i ≤ L*(1+0.51*t)*(z.b-1) +
    z.b/(2*(1-0.51*t))*perCore i
  aggregate : (∑ i ∈ range 21, r i) ≤ z.b*(1+0.51*t)*z.integral +
    z.b/(2*(1-0.51*t))*Y2

namespace LengthComparison
variable {t L : ℝ} {len : ℕ → ℝ} (a : LengthComparison t len L)

theorem each (ht : 0 ≤ t) (hu : t ≤ 0.20) (hL : L ≤ 3.936) (i : ℕ)
    (hi : i ∈ range 21) : a.r i ≤ 0.941*t^2 := by
  have fac : L*(1+0.51*t) ≤ 3.936*1.102 := by
    linarith only [hL,hu,mul_le_mul_of_nonneg_right hL ht]
  have u := mul_le_mul fac (a.z.excess ht hu) (sub_nonneg.mpr a.z.b0) (by norm_num)
  have v := mul_le_mul (a.z.factors ht hu).2 (a.fourier i hi) (a.perCorePos i hi) (by norm_num)
  linarith only [a.single i hi,u,v,sq_nonneg t]

theorem total (ht : 0 ≤ t) (hu : t ≤ 0.20) (hL : L ≤ 3.936) :
    (∑ i ∈ range 21, a.r i) ≤ 4.221*t^2 := by
  have y : a.Y2 ≤ 2.99880*t^2 := by
    linarith only [a.invariant,a.realPart,a.spectrum.bound,
      mul_le_mul_of_nonneg_right hL a.nonnegX,
      mul_le_mul_of_nonneg_right hL (sq_nonneg t),sq_nonneg t]
  obtain ⟨p,q⟩ := a.z.factors ht hu
  have f := mul_le_mul p (a.z.integrated ht hu hL) a.z.integral0 (by norm_num)
  have g := mul_le_mul q y a.nonnegY (by norm_num)
  linarith only [a.aggregate,f,g,sq_nonneg t]

def frame (ht : 0 ≤ t) (hu : t ≤ 0.20) (hL : L ≤ 3.936) : Frame t len L where
  y := a.y
  r := a.r
  eigen := Darts.imageEigen a.preimage a.y a.image
  lower := a.spectrum.bound
  length := a.length
  pos := a.pos
  each := a.each ht hu hL
  total := a.total ht hu hL
end LengthComparison

#print axioms FrameSpectrum.bound
#print axioms LengthComparison.frame
end Klein
