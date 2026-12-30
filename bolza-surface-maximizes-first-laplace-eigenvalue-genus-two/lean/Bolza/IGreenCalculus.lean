import IGreenCenter
import NineteenCalculus

/-! # Scalar calculus from Stokes' theorem

The pointwise divergence of u ∂f gives a continuous scalar, even in a
discontinuous choice of unit frame. The choices u = 1 and u = f give
continuity of the Laplacian and the gradient norm respectively.
Integration of the same identity gives Green's formula for every C¹ test.
-/
namespace Bolza.Quasi.Surface
open Poincare Poincare.Center Complex Filter Topology MeasureTheory Tube
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 22000

variable {X : Type} {p : X → ℂ → X} {u f : X → ℝ} {v : X → ℂ}

namespace GreenDisk

theorem charts (f : X → ℝ) (p : X → ℂ → X) (x : X) :
    f ∘ p x = chart p f x ∘ twice := by
  ext z
  simp [chart,scaled,twice,mul_div_cancel_left₀]

theorem disk_one (h : COne (scaled p) u v) (x : X) :
    ContDiffAt ℝ 1 (u ∘ p x) 0 := by
  rw [charts]
  exact compose_twice (h x).1

theorem disk_two (h : C2 p f) (x : X) :
    ContDiffAt ℝ 2 (f ∘ p x) 0 := by
  rw [charts]
  exact compose_twice (h x)

variable [TopologicalSpace X] (c : Centered p)

include c in
theorem divergence_value (hf : C2 p f) (hu : COne (scaled p) u v) (x : X) :
    divergence p u f x = ⟪v x,grad p f x⟫_ℝ - u x * lap p f x := by
  have e := scaled_divergence (f:=chart p f x) (u:=chart p u x)
    (hu x).1 (hf x) (hu x).2 (hf.cOne x).2
  have a : chart p u x 0 = u x := by simp [chart,scaled,c.center]
  have b : lap p f x = -trace (chart p f x) := rfl
  rw [divergence,field,charts,charts,e,a,b,mul_neg,sub_neg_eq_add]

include c in
theorem continuous_one (h : COne (scaled p) u v) : Continuous u :=
  c.continuous_from_center fun x => (disk_one h x).continuousAt

omit [TopologicalSpace X] in
private theorem one_cOne (p : X → ℂ → X) :
    COne (scaled p) (fun _ => 1) (fun _ => 0) := by
  intro x
  refine ⟨contDiffAt_const,?_⟩
  rw [map_zero]
  exact hasFDerivAt_const _ _

include c in
theorem intrinsic (hf : C2 p f) :
    Continuous f ∧ Continuous (fun x => ‖grad p f x‖^2) ∧ Continuous (lap p f) := by
  have cf := continuous_one c hf.cOne
  have L : Continuous (lap p f) := by
    have d := continuous_divergence c (disk_one (one_cOne p)) (disk_two hf)
    have e : divergence p (fun _ => 1) f = -lap p f := by
      funext x
      rw [divergence_value c hf (one_cOne p),inner_zero_left,one_mul,zero_sub]
      rfl
    rwa [e,continuous_neg_iff] at d
  have d := continuous_divergence c (disk_one hf.cOne) (disk_two hf)
  refine ⟨cf,?_,L⟩
  have e : (fun x => ‖grad p f x‖^2) = fun x => divergence p f f x + f x * lap p f x := by
    funext x
    rw [divergence_value c hf hf.cOne,sub_add_cancel,real_inner_self_eq_norm_sq]
  rw [e]
  exact d.add (cf.mul L)

variable [MeasurableSpace X] {μ : Measure X}

theorem divergence_zero (s : Stokes c μ) (hf : C2 p f) (hu : COne (scaled p) u v) :
    ∫ x, divergence p u f x ∂μ = 0 := by
  have z := (s _ (field_smooth (disk_one hu) (disk_two hf))
    (field_tensor c u (disk_two hf))).2
  rw [show divergence p u f = (fun x => 4 * (lower (field p u f x) 0).re) from rfl,
    integral_const_mul,z,mul_zero]

end GreenDisk

open GreenDisk
variable [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (c : Centered p)

theorem calculus_of_stokes (s : Stokes c μ) : Calculus μ p where
  intrinsic _ hf := GreenDisk.intrinsic c hf
  green := by
    intro f hf u v hu
    have a := continuous_int (μ:=μ)
      ((continuous_one c hu).mul (GreenDisk.intrinsic c hf).2.2)
    have b := continuous_int (μ:=μ)
      (continuous_divergence c (disk_one hu) (disk_two hf))
    have e : (fun x => ⟪v x,grad p f x⟫_ℝ) =
        (fun x => divergence p u f x + u x * lap p f x) := by
      funext x
      rw [divergence_value c hf hu,sub_add_cancel]
    refine ⟨a,?_,?_⟩
    · rw [e]
      exact b.add a
    · rw [e,integral_add b a,divergence_zero c s hf hu,zero_add]

#print axioms GreenDisk.intrinsic
#print axioms calculus_of_stokes
end
end Bolza.Quasi.Surface
