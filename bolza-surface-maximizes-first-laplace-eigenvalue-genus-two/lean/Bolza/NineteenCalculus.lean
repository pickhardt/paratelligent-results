import NineteenGapWeak
import NineteenJet

/-! # The positive Laplacian in centered disk coordinates

Work in ordinary area for the Hilbert space and probability area for
the variational infimum. The integration by parts law here concerns
arbitrary C² and C¹ functions on a closed surface. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Lens
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

variable {X : Type} (p : X → ℂ → X) (f : X → ℝ)

def chart (x : X) := fun z => f (Tube.scaled p x z)
def C2 := ∀ x, ContDiffAt ℝ 2 (chart p f x) 0
def grad (x : X) := (chartJet (chart p f x)).g
def lap (x : X) := (chartJet (chart p f x)).l

theorem coord (L : ℂ →L[ℝ] ℝ) :
    L = innerSL ℝ (⟨L 1,L Complex.I⟩ : ℂ) := by
  ext z
  have e : z.re • (1:ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  conv_lhs => rw [← e]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,innerSL_apply]
  change _ = (z * star (⟨L 1,L Complex.I⟩ : ℂ)).re
  simp [Complex.mul_re]

variable {p f}

theorem C2.cOne (h : C2 p f) : Tube.COne (Tube.scaled p) f (grad p f) := by
  intro x
  refine ⟨(h x).of_le (by norm_num),?_⟩
  have k := ((h x).differentiableAt (by norm_num)).hasFDerivAt
  rw [coord (fderiv ℝ (chart p f x) 0)] at k
  exact k

variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X}

structure Calculus (μ : Measure X) (p : X → ℂ → X) : Prop where
  intrinsic : ∀ f, C2 p f → Continuous f ∧ Continuous (fun x => ‖grad p f x‖^2) ∧
    Continuous (lap p f)
  green : ∀ f, C2 p f → ∀ u v, Tube.COne (Tube.scaled p) u v →
    Integrable (fun x => u x*lap p f x) μ ∧ Integrable (fun x => ⟪v x,grad p f x⟫_ℝ) μ ∧
    (∫ x, u x*lap p f x ∂μ) = ∫ x, ⟪v x,grad p f x⟫_ℝ ∂μ

theorem continuous_int [IsFiniteMeasure μ] {g : X → ℝ} (h : Continuous g) : Integrable g μ :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ltwo [IsFiniteMeasure μ] {g : X → ℝ} (h : Continuous g) : MemLp g 2 μ :=
  (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr (continuous_int (h.pow 2))

theorem Calculus.weak [IsFiniteMeasure ν] (a : Calculus μ p) (h : C2 p f) :
    Integration.Weak ν μ p f (grad p f) (lap p f) := by
  obtain ⟨hf,hg,_⟩ := a.intrinsic _ h
  exact ⟨h.cOne,continuous_int hf,continuous_int (hf.pow 2),continuous_int hg,a.green _ h⟩

#print axioms C2.cOne
#print axioms Calculus.weak
end
end Bolza.Quasi.Surface
