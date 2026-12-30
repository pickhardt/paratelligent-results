import WBochnerChart
import WBochner
import Mathlib.MeasureTheory.Function.L2Space

/-! # From centered disk coefficients to the global adjoint estimate

Use the metric convention ρ(0) = 4. A weight-one test coefficient is
twice its unit-frame component at the center. A weight-two coefficient
is four times its component, and we conjugate that component to use the
Beltrami frame. Only real inner products enter the two integrations by
parts.

The domain consists of genuine L² classes with a specified linear system
of smooth representatives. The pointwise curvature calculation is
performed on these representatives. It requires no evaluation functional
on all of L². -/
namespace Bolza.Lowering
open Poincare MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

def raised (f : ℂ → ℂ) := star (adj2 f 0 / 4)
def leftValue (f : ℂ → ℂ) := lower (adj2 f) 0 / 2
def rightValue (f : ℂ → ℂ) := adj1 (lower f) 0 / 2

theorem raised_add {f g : ℂ → ℂ} (hf : DifferentiableAt ℝ f 0)
    (hg : DifferentiableAt ℝ g 0) :
    raised (fun z => f z + g z) = raised f + raised g := by
  unfold raised
  rw [← star_add]
  apply congrArg star
  simp only [adj2,D,fderiv_add hf hg,ContinuousLinearMap.add_apply]
  ring

theorem raised_smul {f : ℂ → ℂ} (hf : DifferentiableAt ℝ f 0) (r : ℝ) :
    raised (fun z => r • f z) = r • raised f := by
  simp only [Complex.real_smul,raised,Complex.star_def]
  rw [← Complex.conj_ofReal r,← map_mul]
  apply congrArg (starRingEnd ℂ)
  simp only [Complex.conj_ofReal,adj2,D,fderiv_const_mul hf,ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

variable {X : Type*} [MeasurableSpace X]

/-- A common smooth core for the formal adjoints and the integration
by parts formulas for the two consecutive weights. -/
structure DiskTests (μ : Measure X) where
  tests : Submodule ℝ (Lp ℂ 2 μ)
  chart : tests →ₗ[ℝ] X → ℂ → ℂ
  smooth : ∀ t : tests, ∀ᵐ x ∂μ, ContDiffAt ℝ 2 (chart t x) 0 ∧
    chart t x 0 = 2 * (t : Lp ℂ 2 μ) x
  adjoint : ∀ t : tests, MemLp (fun x => raised (chart t x)) 2 μ
  finite : ∀ t : tests, Integrable (fun x =>
    ⟪rightValue (chart t x),(t : Lp ℂ 2 μ) x⟫_ℝ) μ
  left : ∀ t : tests, (∫ x, ⟪leftValue (chart t x),(t : Lp ℂ 2 μ) x⟫_ℝ ∂μ) =
    ∫ x, ‖raised (chart t x)‖^2 ∂μ
  right : ∀ t : tests, (∫ x, ⟪rightValue (chart t x),(t : Lp ℂ 2 μ) x⟫_ℝ ∂μ) =
    ∫ x, ‖lower (chart t x) 0‖^2 ∂μ

namespace DiskTests
variable {μ : Measure X} (s : DiskTests μ)

def adjValue (t : s.tests) : Lp ℂ 2 μ :=
  (s.adjoint t).toLp _

theorem adjValue_ae (t : s.tests) : (s.adjValue t : X → ℂ) =ᵐ[μ]
    fun x => raised (s.chart t x) :=
  (s.adjoint t).coeFn_toLp

def adj : s.tests →ₗ[ℝ] Lp ℂ 2 μ where
  toFun := s.adjValue
  map_add' t u := by
    apply Lp.ext
    filter_upwards [s.adjValue_ae (t+u),s.adjValue_ae t,s.adjValue_ae u,
      Lp.coeFn_add (s.adjValue t) (s.adjValue u),s.smooth t,s.smooth u] with x h a b e j k
    rw [h,e,Pi.add_apply,a,b,map_add,Pi.add_apply]
    exact raised_add (j.1.differentiableAt (by norm_num)) (k.1.differentiableAt (by norm_num))
  map_smul' r t := by
    apply Lp.ext
    filter_upwards [s.adjValue_ae (r • t),s.adjValue_ae t,Lp.coeFn_smul r (s.adjValue t),
      s.smooth t] with x h a e j
    rw [RingHom.id_apply,h,e,Pi.smul_apply,a,map_smul,Pi.smul_apply]
    exact raised_smul (j.1.differentiableAt (by norm_num)) r

theorem bochner_identity (t : s.tests) :
    ‖s.adj t‖ ^ 2 = (∫ x, ‖lower (s.chart t x) 0‖^2 ∂μ) + (1/2)*‖(t : Lp ℂ 2 μ)‖^2 := by
  have eq : ‖s.adj t‖^2 = (∫ x, ‖raised (s.chart t x)‖^2 ∂μ) := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [s.adjValue_ae t] with x h
    rw [real_inner_self_eq_norm_sq]
    change ‖s.adjValue t x‖^2 = _
    rw [h]
  rw [eq,← s.left t,← s.right t,← real_inner_self_eq_norm_sq,L2.inner_def,
    ← integral_const_mul,← integral_add (s.finite t)]
  · apply integral_congr_ae
    filter_upwards [s.smooth t] with x h
    have e : leftValue (s.chart t x) =
        rightValue (s.chart t x) + (1/2 : ℝ) • (t : Lp ℂ 2 μ) x := by
      rw [leftValue,rightValue,commutator (by norm_num) h.1,h.2,Complex.real_smul]
      push_cast
      ring
    rw [e,inner_add_left,real_inner_smul_left]
  · exact (L2.integrable_inner (t : Lp ℂ 2 μ) (t : Lp ℂ 2 μ)).const_mul _

def toLowering : Lowering (Lp ℂ 2 μ) (Lp ℂ 2 μ) where
  tests := s.tests
  adj := s.adj
  bochner t := by
    have h := s.bochner_identity t
    have h0 : 0 ≤ ∫ x, ‖lower (s.chart t x) 0‖^2 ∂μ :=
      integral_nonneg fun x => sq_nonneg _
    linarith only [h,h0]

theorem weak_iff (u r : Lp ℂ 2 μ) : s.toLowering.Weak u r ↔
    ∀ t : s.tests, (∫ x, ⟪u x,raised (s.chart t x)⟫_ℝ ∂μ) =
      ∫ x, ⟪r x,(t : Lp ℂ 2 μ) x⟫_ℝ ∂μ := by
  change (∀ t : s.tests, ⟪u,s.adj t⟫_ℝ = ⟪r,(t : Lp ℂ 2 μ)⟫_ℝ) ↔ _
  apply forall_congr'
  intro t
  rw [L2.inner_def,L2.inner_def]
  apply iff_of_eq
  congr 1
  apply integral_congr_ae
  filter_upwards [s.adjValue_ae t] with x h
  exact congrArg (fun y => ⟪u x,y⟫_ℝ) h

#print axioms bochner_identity
#print axioms toLowering
#print axioms weak_iff
end DiskTests
end
end Bolza.Lowering
