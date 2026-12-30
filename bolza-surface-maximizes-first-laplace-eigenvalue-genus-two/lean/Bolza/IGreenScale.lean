import IGreenJet

/-! # Changing the scale and orientation of a centered disk

The differential u ∂f transforms with one power of the complex
derivative. Passing from Euclidean coordinates at unit scale to the
Poincaré disk introduces two powers of two in its divergence.
-/
namespace Bolza.Quasi.Surface.GreenDisk
open Poincare Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

variable {u f U F : ℂ → ℝ} {z : ℂ} {Z : ℂ → ℂ}

theorem flux_change (h : DifferentiableAt ℂ Z z) (d : DifferentiableAt ℝ F (Z z))
    (a : u z = U (Z z)) (b : f =ᶠ[𝓝 z] F ∘ Z) :
    flux u f z = deriv Z z * flux U F (Z z) := by
  have e : lift f =ᶠ[𝓝 z] lift F ∘ Z := b.mono fun x k => congrArg ofReal k
  have k : D (-I) (lift f) z = D (-I) (lift F ∘ Z) z := by
    unfold D
    rw [e.fderiv_eq]
  have l : lift u z = lift U (Z z) := congrArg ofReal a
  rw [flux,flux,k,l,chain_hol h (lift_diff d)]
  ring

def twice (z : ℂ) : ℂ := 2 * z

theorem twice_d (z : ℂ) : HasDerivAt twice 2 z := by
  simpa only [mul_one] using ((hasDerivAt_id' z).const_mul (2:ℂ))

theorem compose_twice {n : WithTop ℕ∞} (a : ContDiffAt ℝ n f 0) :
    ContDiffAt ℝ n (f ∘ twice) 0 := by
  have c : ContDiffAt ℝ n f (twice 0) := by simpa [twice] using a
  exact c.comp 0 (contDiffAt_const.mul contDiffAt_id)

theorem flux_scale (hu : ContDiffAt ℝ 1 u 0) (hf : ContDiffAt ℝ 2 f 0) :
    D I (flux (u ∘ twice) (f ∘ twice)) 0 = 4 * D I (flux u f) 0 := by
  have zer : twice 0 = 0 := mul_zero _
  have a : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℝ f (twice z) := by
    have e : ∀ᶠ z in 𝓝 (twice 0), ContDiffAt ℝ 2 f z := by
      rw [zer]
      exact hf.eventually (by norm_num)
    exact ((twice_d 0).continuousAt.eventually e).mono fun _ h => h.differentiableAt (by norm_num)
  have E : flux (u ∘ twice) (f ∘ twice) =ᶠ[𝓝 0] fun z => 2 * (flux u f ∘ twice) z := by
    filter_upwards [a] with z hz
    exact (flux_change (U:=u) (twice_d z).differentiableAt hz rfl EventuallyEq.rfl).trans
      (congrArg (fun b => b * flux u f (twice z)) (twice_d z).deriv)
  have e : D I (flux (u ∘ twice) (f ∘ twice)) 0 =
      D I (fun z => 2 * (flux u f ∘ twice) z) 0 := by
    unfold D
    rw [E.fderiv_eq]
  have c : DifferentiableAt ℝ (flux u f) (twice 0) := by
    rw [zer]
    exact (smooth hu hf).differentiableAt le_rfl
  have t := (twice_d 0).differentiableAt
  rw [e,D_mul I (differentiableAt_const _) (c.comp 0 (t.restrictScalars ℝ)),
    D_const,chain_bar t c,zer,(twice_d 0).deriv,map_ofNat]
  ring

theorem scaled_divergence {v w : ℂ} (hu : ContDiffAt ℝ 1 u 0) (hf : ContDiffAt ℝ 2 f 0)
    (hv : HasFDerivAt u (innerSL ℝ v) 0) (hw : HasFDerivAt f (innerSL ℝ w) 0) :
    4 * (lower (flux (u ∘ twice) (f ∘ twice)) 0).re =
      ⟪v,w⟫_ℝ + u 0 * trace f := by
  have k : metricInv 0 = 1/4 := by simp [metricInv,gap]
  rw [lower,k,flux_scale hu hf,← mul_assoc,show (1 / 4 : ℂ) * 4 = 1 by norm_num,
    one_mul,local_divergence hf hv hw]

#print axioms scaled_divergence
end
end Bolza.Quasi.Surface.GreenDisk
