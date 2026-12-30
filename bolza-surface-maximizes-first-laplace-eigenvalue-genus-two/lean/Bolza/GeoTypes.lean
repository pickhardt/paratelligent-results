import GeoSmooth
import GeoProductsSeparate
import GeoDiskModel

/-! Holomorphic type evaluated on complexified tangent vectors. The
new antiholomorphic line is the kernel of dz + μ dż. The geometric
input is stated for all uniformly elliptic smooth parameters. -/
namespace Bolza.Geo
open PC PeriodHodge MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def Elliptic {T : Type} (b : T → ℂ) : Prop :=
  ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x, ‖b x‖ ≤ k

def OfType (b f g : ℂ) : Prop :=
  ∀ v w : ℂ, v + b*w = 0 → f*v + conj g*w = 0

theorem ofType_iff (b f g : ℂ) : OfType b f g ↔ conj g = b*f := by
  constructor
  · intro e
    have a := e (-b) 1 (by ring)
    linear_combination a
  · intro e v w h
    rw [e]
    linear_combination f*h

variable {T H U A X : Type} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A]
    {M : H →ₗ[ℝ] U →ₗ[ℝ] U}

/-- A marked smooth complex structure integrating a Beltrami tensor.
A holomorphic class has a closed representative vanishing on the
antiholomorphic tangent line, with its ordinary topological periods. -/
structure Structures (F : Family X) (s : Smooth F.ref U A) (b : GeoProducts.Coeffs μ M) where
  deform : H → Marked X
  realize : ∀ h, Elliptic (b.bel h) → ∀ z ∈ (F.fiber (deform h).point).hol,
    ∃ u : U × U, s.closed u ∧ s.periods u = Change.complexify (deform h).change z ∧
      ∀ᵐ t ∂μ, OfType (b.bel h t) (b.one u.1 t) (b.one u.2 t)

variable (b : GeoProducts.Coeffs μ M)

theorem elliptic (m : PeriodDisk.Model μ b.bel) {h : H} (hh : ‖h‖ ≤ 0.033) :
    Elliptic (b.bel h) := by
  refine ⟨0.01815, by norm_num, by norm_num, fun x => ?_⟩
  exact (m.pointwise b.hnorm h x).trans (by linarith)

theorem identify (h : H) (u : U × U)
    (p : ∀ᵐ t ∂μ, OfType (b.bel h t) (b.one u.1 t) (b.one u.2 t)) :
    (u.1, M h u.1) = u := by
  refine Prod.ext rfl ?_
  change M h u.1 = u.2
  apply b.eq_of_ae
  filter_upwards [b.multiply h u.1,p] with t ht hp
  exact (starRingEnd ℂ).injective (ht.trans ((ofType_iff _ _ _).mp hp).symm)

#print axioms elliptic
#print axioms identify
end
end Bolza.Geo
