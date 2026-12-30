import NineteenGap
import NineteenWindow

/-! # A weak Laplacian supplies every quasimode spectral identity

The test against a constant handles the extra coordinate in the full
basis. For the other coordinates Green's identity is used twice, with
the eigenfunction and the glued function in opposite roles. This
argument does not require the glued function to have zero mean. -/
namespace Bolza.Quasi.Integration
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3100000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X]

structure Weak (ν μ : Measure X) (p : X → ℂ → X)
    (f : X → ℝ) (g : X → ℂ) (h : X → ℝ) : Prop where
  smooth : Tube.COne (Tube.scaled p) f g
  int : Integrable f ν
  square : Integrable (fun x => f x^2) ν
  energy : Integrable (fun x => ‖g x‖^2) ν
  green : ∀ (u : X → ℝ) (v : X → ℂ), Tube.COne (Tube.scaled p) u v →
    Integrable (fun x => u x*h x) μ ∧ Integrable (fun x => ⟪v x,g x⟫_ℝ) μ ∧
    (∫ x, u x*h x ∂μ) = ∫ x, ⟪v x,g x⟫_ℝ ∂μ

variable {ν μ : Measure X} {p : X → ℂ → X}
    {b : Spectrum (Lp ℝ 2 μ)} {lam : ℕ → ℝ} {f h : X → ℝ} {g : X → ℂ}

theorem Weak.constant (w : Weak ν μ p f g h) (q : ℝ) :
    (∫ x, q*h x ∂μ) = 0 := by
  have hq : Tube.COne (Tube.scaled p) (fun _ => q) (fun _ => 0) := by
    intro x
    exact ⟨contDiffAt_const, by
      simpa only [map_zero] using (hasFDerivAt_const (𝕜 := ℝ) q (0:ℂ))⟩
  simpa only [inner_zero_left,integral_zero] using (w.green _ _ hq).2.2

variable (d : Integration ν μ p b lam)
include d

theorem coefficient {F H : Lp ℝ 2 μ} (w : Weak ν μ p f g h)
    (hf : (F : X → ℝ) =ᵐ[μ] f) (hh : (H : X → ℝ) =ᵐ[μ] h) (k : ℕ) :
    ⟪b.fn k,H⟫_ℝ = withZero lam k * ⟪b.fn k,F⟫_ℝ := by
  cases k with
  | zero =>
    rw [withZero,zero_mul,pairing d.constant hh]
    exact w.constant _
  | succ i =>
    rw [withZero,pairing (d.version i) hh,pairing (d.version i) hf,
      (w.green _ _ (d.smooth i)).2.2,
      (d.green i _ _ w.smooth w.int w.square w.energy).2]

theorem weak {F R : Lp ℝ 2 μ} {c : ℝ} (w : Weak ν μ p f g h)
    (hf : (F : X → ℝ) =ᵐ[μ] f)
    (hr : (R : X → ℝ) =ᵐ[μ] fun x => h x - c * f x) (k : ℕ) :
    ⟪b.fn k,R⟫_ℝ = (withZero lam k - c) * ⟪b.fn k,F⟫_ℝ := by
  have hh : (⇑(R+c • F)) =ᵐ[μ] h := by
    filter_upwards [Lp.coeFn_add R (c • F),Lp.coeFn_smul c F,hf,hr] with x ha hb hc hd
    rw [ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul,hc,hd,sub_add_cancel]
  have q := d.coefficient w hf hh k
  rw [inner_add_right,real_inner_smul_right] at q
  linarith only [q]

#print axioms Weak.constant
#print axioms coefficient
#print axioms weak
end
end Bolza.Quasi.Integration
