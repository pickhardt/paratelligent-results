import GSpectral

/-! # Integrating the spectral coefficients

Use probability Haar measure on the compact unit tangent bundle. The
vector `u` is the conjugate of the three lowest-weight functions, so
`sectionValue b i` is their linear combination with coefficients `b i`.
The real Maass functions `φ` are pulled back from the base. We construct
the Hermitian operator at each positive spectral index as a Bochner
integral, keeping the constant function separate.
-/
namespace Klein.KMP
open Moments MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

structure Fields where
  Ω : Type
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [meas : MeasurableSpace Ω]
  [opens : OpensMeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  u : Ω → U
  φ : ℕ → Ω → ℝ
  forms : Continuous u
  modes : ∀ n, Continuous (φ n)
  normalize : ∀ v w : U,
    (∫ x, ⟪u x,v⟫_ℂ * conj ⟪u x,w⟫_ℂ ∂μ) = ⟪w,v⟫_ℂ

attribute [instance] Fields.top Fields.compact Fields.meas Fields.opens Fields.prob

namespace Fields
variable (d : Fields)

def sectionValue (b : Basis3) (i : Fin 3) (x : d.Ω) := ⟪d.u x,b i⟫_ℂ

def c (b : Basis3) (n : ℕ) (i j : Fin 3) : ℂ :=
  ∫ x, d.sectionValue b i x * conj (d.sectionValue b j x) * (d.φ n x : ℂ) ∂d.μ

def c₀ (b : Basis3) (i j : Fin 3) : ℂ :=
  ∫ x, d.sectionValue b i x * conj (d.sectionValue b j x) ∂d.μ

theorem mass (b : Basis3) (i j : Fin 3) : d.c₀ b i j = if i = j then 1 else 0 := by
  unfold c₀ sectionValue
  rw [d.normalize]
  split
  · subst j
    rw [inner_self_eq_norm_sq_to_K,b.orthonormal.1 i]
    simp
  · exact b.inner_eq_zero (Ne.symm ‹i ≠ j›)

def kernel (n : ℕ) (v : U) (x : d.Ω) : U := (⟪d.u x,v⟫_ℂ * (d.φ n x : ℂ)) • d.u x

theorem int_kernel (n : ℕ) (v : U) : Integrable (d.kernel n v) d.μ := by
  have cont : Continuous (d.kernel n v) :=
    ((d.forms.inner continuous_const).mul (Complex.continuous_ofReal.comp (d.modes n))).smul d.forms
  exact cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def operator (n : ℕ) : U →ₗ[ℂ] U where
  toFun v := ∫ x, d.kernel n v x ∂d.μ
  map_add' v w := by
    rw [← integral_add (d.int_kernel n v) (d.int_kernel n w)]
    simp only [kernel,inner_add_right,add_mul,add_smul]
  map_smul' z v := by
    rw [RingHom.id_apply,← integral_smul]
    simp only [kernel,inner_smul_right,smul_smul,mul_assoc]

theorem action (n : ℕ) (v w : U) : ⟪w,d.operator n v⟫_ℂ =
    ∫ x, ⟪d.u x,v⟫_ℂ * conj ⟪d.u x,w⟫_ℂ * (d.φ n x : ℂ) ∂d.μ := by
  have eq : (∫ x, ⟪w,d.kernel n v x⟫_ℂ ∂d.μ) = ⟪w,d.operator n v⟫_ℂ :=
    (innerSL ℂ w).integral_comp_comm (d.int_kernel n v)
  rw [← eq]
  congr 1
  funext x
  rw [kernel,inner_smul_right,inner_conj_symm]
  ring

theorem entry (b : Basis3) (n : ℕ) (i j : Fin 3) :
    d.c b n i j = ⟪b j,d.operator n (b i)⟫_ℂ := (d.action n _ _).symm

theorem hermitian (n : ℕ) : (d.operator n).IsSymmetric := by
  intro v w
  rw [← inner_conj_symm, d.action, d.action, ← integral_conj]
  congr 1
  funext x
  simp only [map_mul,starRingEnd_self_apply,Complex.conj_ofReal]
  ring

#print axioms hermitian
end Fields
end
end Klein.KMP
