import JMGallery
import JMPhase

/-! # Arclength and first derivatives on a reflected edge

The entries of the restriction are Euclidean derivatives expressed in
the oriented frame of each bank. Only the normal derivative gets an
extra sign. The remaining scalar density converts the Euclidean
stress integral to its hyperbolic counterpart. -/
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

namespace Gallery
open Column
open Column.Trial (backward inverseIndex stressFields)

def radialWeight (s : ℕ) (y : ℝ) : ℂ :=
  (Slice.speed s/2) * (1 - (Slice.mirror s false).z y * (Slice.mirror s false).w y)

/-- Tangent (false) and positive normal (true) components. -/
abbrev Readout := ℕ → Bool → ℕ → ℝ → ℂ

def raw (b : ℕ) (n : Bool) (i : ℕ) (y : ℝ) : ℂ :=
  (Trial.trace (tile b).1 (inverseIndex (tile b).2 i) n).field true y

def sideValue (D : Readout) (i j b : ℕ) (y : ℝ) :=
  radialWeight (tile b).1 y *
    (D b false i y * conj (D b true j y) + D b true i y * conj (D b false j y))

def contribution (D : Readout) (i j b : ℕ) :=
  (∫ y in (-1:ℝ)..1, sideValue D i j b y)/2

structure Transport (D : Readout) : Prop where
  tangent : ∀ b ∈ range 36, ∀ i < 8, ∀ y ∈ Set.Icc (-1:ℝ) 1,
    D b false i y = phase (tile b).2 i * raw b false i y
  normal : ∀ b ∈ range 36, ∀ i < 8, ∀ y ∈ Set.Icc (-1:ℝ) 1,
    D b true i y = orient (tile b).2 * phase (tile b).2 i * raw b true i y

variable {D : Readout} (t : Transport D)
include t

theorem Transport.point (i j b : ℕ) (hi : i < 8) (hj : j < 8) (hb : b ∈ range 36)
    (y : ℝ) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    sideValue D i j b y = (stressFields i j b 0).value y := by
  rw [sideValue,t.tangent b hb i hi y hy,t.normal b hb i hi y hy,
    t.tangent b hb j hj y hy,t.normal b hb j hj y hy,Gallery.stress]
  simp only [radialWeight,raw,tile,Trial.stressFields,if_true,Trial.stress,
    StressFields.value,Trial.real_conjugate,backward,zero_add]
  simp only [Trial.trace,EdgeTrace.ofPhases]
  ring

theorem Transport.integral (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    (∑ b ∈ range 36, contribution D i j b) = bankIntegral i j := by
  apply sum_congr rfl
  intro b hb
  unfold contribution edgeMean
  congr 1
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact fun y hy => t.point i j b hi hj hb y hy

#print axioms Transport.integral
end Gallery
end
end Klein.Stability
