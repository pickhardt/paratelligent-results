import RealL2Base
import GeoSmooth

/-!
The smooth calculus on the reference curve is independent of the
choice of basis. Once ordinary holomorphic differentials and their
periods are given, normalize them simultaneously in cohomology and in
the L² model. The a.e. identity for the representatives follows from
the scalar action on L².
-/
namespace Bolza.Geo
open MeasureTheory PC PeriodHodge RealL2
open Complex (I)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

structure Calculus {T : Type} [MeasurableSpace T] (μ : Measure T) (A : Type)
    [AddCommGroup A] [Module ℂ A] where
  closed : U μ × U μ → Prop
  periods : U μ × U μ → Ambient
  riemann : ∀ a b, closed a → closed b →
    cross (periods a) (periods b) = -2 * I * wedge a b
  conjugate : ∀ a, closed a → closed a.swap ∧ periods a.swap = bar (periods a)
  del : A →ₗ[ℂ] U μ
  j : A →ₗ[ℝ] A
  involution : Function.Involutive j
  exactForm : ∀ w, closed (del w,del (j w)) ∧ periods (del w,del (j w)) = 0
  hol : Submodule ℂ (U μ)
  hol_closed : ∀ y ∈ hol, closed (y,0)
  riemannRoch : Module.finrank ℂ hol = 2
  forms : Set (U μ)
  dense_forms : Dense forms
  hodge : ∀ x ∈ forms, ∃ w : A, ∃ y ∈ hol, x = del w + y
  period_smul : ∀ (z : ℂ) (u : U μ), u ∈ hol → periods (z • u,0) = z • periods (u,0)

namespace Calculus
variable {T A : Type} [MeasurableSpace T] {μ : Measure T}
    [AddCommGroup A] [Module ℂ A] (c : Calculus μ A)
    (r : Reference) (ω : Fin 2 → U μ) (hω : ∀ i, ω i ∈ c.hol)
    (read : ∀ i, c.periods (ω i,0) = r.raw i)

def smooth : Smooth r (U μ) A where
  closed := c.closed
  periods := c.periods
  riemann := c.riemann
  conjugate := c.conjugate
  eta i := (κ * Fixed.scale)⁻¹ • ω i
  basic i := by
    refine ⟨c.hol_closed _ (c.hol.smul_mem _ (hω i)), ?_⟩
    rw [c.period_smul _ _ (hω i), read]
    rfl
  del := c.del
  j := c.j
  involution := c.involution
  exactForm := c.exactForm
  hol := c.hol
  hol_closed := c.hol_closed
  riemannRoch := c.riemannRoch
  eta_mem i := c.hol.smul_mem _ (hω i)
  forms := c.forms
  dense_forms := c.dense_forms
  hodge := c.hodge

theorem eta_apply (i : Fin 2) :
    ∀ᵐ t ∂μ, (c.smooth r ω hω read).eta i t = (κ * Fixed.scale)⁻¹ * ω i t :=
  Lp.coeFn_smul (κ * Fixed.scale)⁻¹ (ω i)

theorem monic (x y : T → ℂ) (ρ : T → ℝ) (i : Fin 2)
    (e : ∀ᵐ t ∂μ, ω i t = x t ^ i.val / y t / Real.sqrt (ρ t)) :
    ∀ᵐ t ∂μ, (c.smooth r ω hω read).eta i t =
      x t ^ i.val * (κ * Fixed.scale)⁻¹ / y t / Real.sqrt (ρ t) := by
  filter_upwards [c.eta_apply r ω hω read i, e] with t ht he
  rw [ht, he]
  ring

#print axioms smooth
#print axioms eta_apply
#print axioms monic
end Calculus
end
end Bolza.Geo
