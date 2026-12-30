import WBound
import WNormPeriod
import Mathlib.Data.Complex.FiniteDimensional

/-! # Identifying the weak kernel with a period space

A complex three-dimensional space of quadratic differentials maps into
the real weak kernel by conjugated evaluation. The area pairing gives
injectivity. A six-dimensional upper bound on the kernel then supplies
a lift for every projected column. -/
namespace Bolza.Quasi.Weight
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 450000
set_option maxRecDepth 18000

variable {X Q : Type} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {d : Operator μ}

structure Periods (d : Operator μ) (Q : Type) [NormedAddCommGroup Q]
    [InnerProductSpace ℂ Q] where
  value : X → Q →ₗ[ℂ] ℂ
  rank : Module.finrank ℂ Q = 3
  hermitian : ∀ u v, ⟪u,v⟫_ℂ = ∫ x, star (value x u) * value x v ∂μ
  frame : X → ℂ
  unit : ∀ x, ‖frame x‖ = 1
  finite : ∀ y, MemLp (fun x => frame x * star (value x y)) 2 μ
  weak : ∀ y, (finite y).toLp _ ∈ d.harmonic
  dimension : Module.finrank ℝ d.harmonic = 6

namespace Periods
variable (t : Periods d Q)

def eval (y : Q) (x : X) := t.frame x * star (t.value x y)
def realize (y : Q) : L μ := (t.finite y).toLp _

theorem rep (y : Q) : (t.realize y : X → ℂ) =ᵐ[μ] t.eval y :=
  (t.finite y).coeFn_toLp

def map : Q →ₗ[ℝ] L μ where
  toFun := t.realize
  map_add' u v := by
    apply Lp.ext
    filter_upwards [t.rep (u+v), t.rep u, t.rep v, Lp.coeFn_add (t.realize u) (t.realize v)]
      with x h a b c
    rw [h,c,Pi.add_apply,a,b]
    simp [eval,mul_add]
  map_smul' r u := by
    apply Lp.ext
    filter_upwards [t.rep (r • u),t.rep u,Lp.coeFn_smul r (t.realize u)] with x h a b
    change t.realize (r • u) x = (r • t.realize u : L μ) x
    rw [h,b,Pi.smul_apply,a,eval,eval,← Complex.coe_smul,map_smul,smul_eq_mul,
      star_mul',Complex.real_smul]
    simp [Complex.star_def]
    ring

theorem injective : Function.Injective t.map := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y h
  have z : ∀ᵐ x ∂μ, t.value x y = 0 := by
    have e := t.rep y
    change t.realize y = 0 at h
    rw [h] at e
    filter_upwards [e,Lp.coeFn_zero ℂ 2 μ] with x a b
    rw [b,eval] at a
    have n : t.frame x ≠ 0 := norm_ne_zero_iff.mp ((t.unit x).trans_ne one_ne_zero)
    exact star_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_left n)
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  rw [t.hermitian]
  apply integral_eq_zero_of_ae
  filter_upwards [z] with x e
  simp [e]

theorem onto : LinearMap.range t.map = d.harmonic := by
  haveI : FiniteDimensional ℝ d.harmonic :=
    FiniteDimensional.of_finrank_pos (by rw [t.dimension]; norm_num)
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨y,rfl⟩
    exact t.weak y
  rw [LinearMap.finrank_range_of_inj t.injective,← Module.finrank_mul_finrank ℝ ℂ Q,
    Complex.finrank_real_complex,t.rank,t.dimension]

include t in
theorem lift {v : L μ} (h : v ∈ d.harmonic) :
    ∃ y, (v : X → ℂ) =ᵐ[μ] t.eval y := by
  rw [← t.onto] at h
  obtain ⟨y,rfl⟩ := h
  exact ⟨y,t.rep y⟩

theorem regular {ν : Measure X} [IsProbabilityMeasure ν] {d : Operator (A ν)}
    (t : Periods d Q) {p a}
    (localForm : ∀ y, AnalyticSection p a (t.eval y)) : Regular d p a := by
  intro v hv
  obtain ⟨y,e⟩ := t.lift hv
  exact ⟨_,e,localForm y⟩

#print axioms onto
#print axioms regular
end Periods
end
end Bolza.Quasi.Weight
