import WCoreAnalytic
import WPointGerm
import WPeriod

/-! # The kernel has real dimension six

The complex period model is the full three-dimensional space of
analytic quadratic differentials. Stokes proves inclusion in the
weak kernel. Elliptic regularity gives the converse. -/
namespace Bolza.Poincare.Center
open Tube Metric Filter Topology MeasureTheory Quasi.Weight
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 450000
set_option maxRecDepth 18000

variable {X Q : Type} [MeasurableSpace X] [TopologicalSpace X]
    {p : X → ℂ → X} {μ : Measure X} {c : Tube.Centered p}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

structure AnalyticModel (c : Tube.Centered p) (μ : Measure X)
    (Q : Type) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] where
  value : X → Q →ₗ[ℂ] ℂ
  rank : Module.finrank ℂ Q = 3
  hermitian : ∀ u v, ⟪u,v⟫_ℂ = ∫ x, star (value x u) * value x v ∂μ
  frame : X → ℂ
  unit : ∀ x, ‖frame x‖ = 1
  measurable : ∀ y, Measurable (fun x => frame x * star (value x y))
  analytic : ∀ y, AnalyticSection p (square c) (fun x => frame x * star (value x y))
  full : ∀ v, AnalyticSection p (square c) v → ∃ y, v =ᵐ[μ] (fun x => frame x * star (value x y))

namespace AnalyticModel
variable (t : AnalyticModel c μ Q)
def eval (y : Q) (x : X) := t.frame x * star (t.value x y)

variable [CompactSpace X] [IsFiniteMeasure μ]

theorem finite (y : Q) : MemLp (t.eval y) 2 μ := by
  have h : Continuous (fun x => ‖t.eval y x‖) := by
    have pos : 0 < diskRadius := by
      rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
    apply c.norm_from_analytic
    intro x
    obtain ⟨H,a,_,e⟩ := t.analytic y x
    refine ⟨H,a 0 (mem_closedBall_self pos.le),?_⟩
    filter_upwards [ball_mem_nhds (0:ℂ) pos] with z hz
    dsimp only at e
    rw [eval,e z hz,express,norm_mul,square_unit,one_mul,norm_smul,norm_star,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  obtain ⟨m,k⟩ := (isCompact_range h).bddAbove
  exact MemLp.of_bound (t.measurable y).aestronglyMeasurable m
    (Eventually.of_forall fun x => k (Set.mem_range_self x))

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

variable {s : Stokes c μ} (d : (atlas c s).Core)

theorem weak (y : Q) : t.map y ∈ d.diskTests.toLowering.harmonic :=
  analytic_mem d (t.rep y) (t.analytic y)

def Weyl : Prop :=
  ∀ u ∈ d.diskTests.toLowering.harmonic, ∃ v, (u : X → ℂ) =ᵐ[μ] v ∧ AnalyticSection p (square c) v

theorem range (w : Weyl d) : LinearMap.range t.map = d.diskTests.toLowering.harmonic := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    exact t.weak d y
  · intro u hu
    obtain ⟨v,hv,a⟩ := w u hu
    obtain ⟨y,e⟩ := t.full v a
    exact ⟨y,Lp.ext ((t.rep y).trans (hv.trans e).symm)⟩

include t in
theorem dimension (w : Weyl d) : Module.finrank ℝ d.diskTests.toLowering.harmonic = 6 := by
  rw [← t.range d w,LinearMap.finrank_range_of_inj t.injective,
    ← Module.finrank_mul_finrank ℝ ℂ Q,Complex.finrank_real_complex,t.rank]

def periods (w : Weyl d) : Periods d.diskTests.toLowering Q where
  value := t.value
  rank := t.rank
  hermitian := t.hermitian
  frame := t.frame
  unit := t.unit
  finite := t.finite
  weak := t.weak d
  dimension := t.dimension d w

#print axioms weak
#print axioms dimension
#print axioms periods
end AnalyticModel
end
end Bolza.Poincare.Center
