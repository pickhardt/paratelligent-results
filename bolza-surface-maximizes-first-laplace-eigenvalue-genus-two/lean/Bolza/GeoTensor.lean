import GeoIntrinsic

/-! Smoothness in a measurable unit frame. A change of frame preserves
the scalar coefficient of a real endomorphism and multiplies its
antilinear coefficient by a unit phase. Accordingly the two coefficients
belong to different spaces of smooth sections. -/
namespace Bolza.Geo
open PC PeriodHodge MeasureTheory
open Complex (I)
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

structure SmoothFields (T : Type) where
  scalar : Set (T → ℂ)
  tensor : Set (T → ℂ)
  const : ∀ c, (fun _ => c) ∈ scalar
  add : ∀ f ∈ scalar, ∀ g ∈ scalar, (fun x => f x + g x) ∈ scalar
  mul : ∀ f ∈ scalar, ∀ g ∈ scalar, (fun x => f x * g x) ∈ scalar
  inverse : ∀ f ∈ scalar, (∀ x, f x ≠ 0) → (fun x => (f x)⁻¹) ∈ scalar
  normSq : ∀ ν ∈ tensor, (fun x => ((‖ν x‖ ^ 2 : ℝ) : ℂ)) ∈ scalar
  action : ∀ f ∈ scalar, ∀ ν ∈ tensor, (fun x => f x * ν x) ∈ tensor

variable {T H U A X : Type} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [AddCommGroup A] [Module ℂ A] {M : H →ₗ[ℝ] U →ₗ[ℝ] U}
    {F : Family X}

def endomorphism (a c : T → ℂ) (x : T) (v : ℂ) := a x * v + c x * conj v

/-- Smooth integrability on an oriented surface with its marked de Rham
interpretation. A holomorphic differential is closed and complex linear
for the new almost complex structure. The statement quantifies over
all smooth positive almost complex structures on the surface. -/
def SurfaceIntegrability (s : Smooth F.ref U A) (b : GeoProducts.Coeffs μ M)
    (R : SmoothFields T) : Prop :=
  ∀ a ∈ R.scalar, ∀ c ∈ R.tensor,
    (∀ x v, endomorphism a c x (endomorphism a c x v) = -v) →
    (∀ x v, v ≠ 0 → 0 < (conj v * endomorphism a c x v).im) →
    ∃ D : Marked X, ∀ z ∈ (F.fiber D.point).hol, ∃ u : U × U,
      s.closed u ∧ s.periods u = Change.complexify D.change z ∧
      ∀ᵐ t ∂μ, ∀ v : ℂ,
        b.one u.1 t * endomorphism a c t v + conj (b.one u.2 t) * conj (endomorphism a c t v) =
          I * (b.one u.1 t * v + conj (b.one u.2 t) * conj v)

omit [MeasurableSpace T] in
theorem Elliptic.lt {ν : T → ℂ} (h : Elliptic ν) (x : T) : ‖ν x‖ < 1 := by
  obtain ⟨k,_,e,p⟩ := h
  exact (p x).trans_lt e

namespace SmoothFields
variable (R : SmoothFields T) {ν : T → ℂ}

def denominator (ν : T → ℂ) (x : T) : ℂ := 1 - ((‖ν x‖^2 : ℝ) : ℂ)

def linearPart (ν : T → ℂ) (x : T) : ℂ :=
  I * (1 + ((‖ν x‖^2 : ℝ) : ℂ)) * (denominator ν x)⁻¹

def antiPart (ν : T → ℂ) (x : T) : ℂ := (I*2 * (denominator ν x)⁻¹) * ν x

omit [MeasurableSpace T] in
theorem denom (p : ν ∈ R.tensor) (e : Elliptic ν) :
    (fun x => (denominator ν x)⁻¹) ∈ R.scalar := by
  apply R.inverse
  · simpa only [denominator,neg_one_mul,sub_eq_add_neg] using
      R.add _ (R.const 1) _ (R.mul _ (R.const (-1)) _ (R.normSq ν p))
  · intro x
    have k := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (e.lt x) (by decide : (2:ℕ) ≠ 0))
    unfold denominator
    exact_mod_cast k.ne'

omit [MeasurableSpace T] in
theorem smooth_J (p : ν ∈ R.tensor) (e : Elliptic ν) :
    linearPart ν ∈ R.scalar ∧ antiPart ν ∈ R.tensor :=
  ⟨R.mul _ (R.mul _ (R.const I) _ (R.add _ (R.const 1) _ (R.normSq ν p))) _ (R.denom p e),
   R.action _ (R.mul _ (R.const (I*2)) _ (R.denom p e)) _ p⟩

#print axioms smooth_J
end SmoothFields
end
end Bolza.Geo
