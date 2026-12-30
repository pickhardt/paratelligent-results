import WStokesAtlas
import WBochnerGreen

/-! # Integration by parts from Stokes on the disk atlas

A weight-one test gives two one-forms, by pairing with its lowered
or raised coefficient. The same second pairing also works for a
smooth glued quadratic section. All three integrations by parts are
instances of the one Stokes hypothesis. -/
namespace Bolza.Poincare.Atlas
open MeasureTheory Lowering
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {a : Atlas μ}

structure Core (a : Atlas μ) where
  tests : Submodule ℝ (Lp ℂ 2 μ)
  chart : tests →ₗ[ℝ] X → ℂ → ℂ
  center : ∀ t : tests, ∀ᵐ x ∂μ, chart t x 0 = 2 * (t : Lp ℂ 2 μ) x
  twice : ∀ t : tests, ∀ x, ContDiffAt ℝ 2 (chart t x) 0
  form : ∀ t : tests, a.Form 1 (chart t)
  quad : ∀ t : tests, a.Form 2 (fun x => adj2 (chart t x))
  scalar : ∀ t : tests, a.Form 0 (fun x => lower (chart t x))
  finite_quad : ∀ t : tests, MemLp (fun x => raised (chart t x)) 2 μ
  finite_scalar : ∀ t : tests, MemLp (fun x => lower (chart t x) 0) 2 μ

namespace Core
variable (s : Core a)

theorem left (t : s.tests) :
    (∫ x, ⟪leftValue (s.chart t x),(t : Lp ℂ 2 μ) x⟫_ℝ ∂μ) =
      ∫ x, ‖raised (s.chart t x)‖^2 ∂μ := by
  refine (a.equal (a.second (s.quad t) (s.form t)) ?_ (s.finite_quad t).norm.integrable_sq).2
  filter_upwards [s.center t] with x h
  have z : s.chart t x 0 / 2 = (t : Lp ℂ 2 μ) x := by rw [h]; ring
  rw [flux2_identity ((s.quad t).smooth x |>.differentiableAt le_rfl)
    ((s.form t).smooth x |>.differentiableAt le_rfl),z]
  change ⟪leftValue (s.chart t x),(t : Lp ℂ 2 μ) x⟫_ℝ -
    ⟪raised (s.chart t x),raised (s.chart t x)⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq]

theorem right (t : s.tests) :
    Integrable (fun x => ⟪rightValue (s.chart t x),(t : Lp ℂ 2 μ) x⟫_ℝ) μ ∧
    (∫ x, ⟪rightValue (s.chart t x),(t : Lp ℂ 2 μ) x⟫_ℝ ∂μ) =
      ∫ x, ‖lower (s.chart t x) 0‖^2 ∂μ := by
  refine a.equal' (a.first (s.form t) (s.scalar t)) ?_ (s.finite_scalar t).norm.integrable_sq
  filter_upwards [s.center t] with x h
  have z : s.chart t x 0 / 2 = (t : Lp ℂ 2 μ) x := by rw [h]; ring
  rw [flux1_identity ((s.form t).smooth x |>.differentiableAt le_rfl)
    ((s.scalar t).smooth x |>.differentiableAt le_rfl),z,real_inner_self_eq_norm_sq]
  exact congrArg (_ - ·) (real_inner_comm _ _)

def diskTests : DiskTests μ where
  tests := s.tests
  chart := s.chart
  smooth t := (s.center t).mono fun x h => ⟨s.twice t x,h⟩
  adjoint := s.finite_quad
  finite t := (s.right t).1
  left := s.left
  right t := (s.right t).2

open Quasi.Weight in
theorem green {raw : X → ℂ} {u : Lp ℂ 2 μ} (g : CenteredSection raw u)
    (f : a.Form 2 g.chart) : g.Green s.diskTests := by
  intro t
  have l := L2.integrable_inner (𝕜 := ℝ) u (s.diskTests.adjValue t)
  have k : Integrable (fun x => ⟪u x,raised (s.chart t x)⟫_ℝ) μ := by
    apply l.congr
    filter_upwards [s.diskTests.adjValue_ae t] with x h
    rw [h]
    rfl
  symm
  refine (a.equal (a.second f (s.form t)) ?_ k).2
  filter_upwards [g.center,s.center t] with x h e
  have z : s.chart t x 0 / 2 = (t : Lp ℂ 2 μ) x := by rw [e]; ring
  rw [flux2_identity ((f.smooth x).differentiableAt le_rfl)
    ((s.form t).smooth x |>.differentiableAt le_rfl),z,h]
  rfl

#print axioms diskTests
#print axioms green
end Core
end
end Bolza.Poincare.Atlas
