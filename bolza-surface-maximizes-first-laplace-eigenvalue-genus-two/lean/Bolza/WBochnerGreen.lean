import WBochnerTests
import WCutoff
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-! # The actual lowering derivative of a centered quadratic section

The local polynomial blend is one quarter of the quadratic coefficient.
This accounts for ρ(0) = 4. At weight one the metric converts a coefficient
into its component by dividing by two. The resulting expression agrees
with the derivative used by the cutoff estimate. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

theorem lowering_scale {F : ℂ → ℂ} (h : DifferentiableAt ℝ F 0) :
    Poincare.lower (fun z => 4 * F z) 0 / 2 = lower F := by
  simp only [Poincare.lower,Poincare.metricInv,Poincare.gap,Poincare.D,lower,
    fderiv_const_mul h,ContinuousLinearMap.smul_apply,smul_eq_mul,zero_mul]
  ring

theorem blend_diff {P U V : ℂ → ℂ} {a b : ℂ → ℝ} (h : Overlap P U V a b) :
    DifferentiableAt ℝ (blend P U V a b) 0 := by
  have n : DifferentiableAt ℝ (num P U V a b) 0 :=
    (h.hp.restrictScalars ℝ).add ((h.first.lift_diff.mul (h.hu.restrictScalars ℝ)).add
      (h.second.lift_diff.mul (h.hv.restrictScalars ℝ)))
  have d : DifferentiableAt ℝ (den a b) 0 :=
    (differentiableAt_const 1).add (h.first.lift_diff.add h.second.lift_diff)
  unfold blend
  simp only [div_eq_mul_inv]
  exact n.mul (d.inv h.den_ne)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Here the chart stores the quadratic coefficient and both raw and glued
fields are expressed in the conjugate unit frame. -/
structure CenteredSection (raw : X → ℂ) (u : Lp ℂ 2 μ) where
  chart : X → ℂ → ℂ
  measurable : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => chart x z)
  center : ∀ᵐ x ∂μ, u x = star (chart x 0 / 4)
  localForm : ∀ᵐ x ∂μ, ∃ P U V a b, Overlap P U V a b ∧ raw x = star (P 0) ∧
    chart x =ᶠ[𝓝 0] fun z => 4 * blend P U V a b z

namespace CenteredSection
variable {raw : X → ℂ} {u : Lp ℂ 2 μ} (g : CenteredSection raw u)

def residual (x : X) := Poincare.lower (g.chart x) 0 / 2

theorem patches : ∀ᵐ x ∂μ, Patch (raw x) (u x) (g.residual x) := by
  filter_upwards [g.center,g.localForm] with x c l
  obtain ⟨P,U,V,a,b,h,e,k⟩ := l
  refine ⟨P,U,V,a,b,h,e,?_,?_⟩
  · rw [c,k.self_of_nhds]
    congr 1
    ring
  · unfold residual
    rw [← lowering_scale (blend_diff h)]
    unfold Poincare.lower Poincare.D
    rw [k.fderiv_eq]

theorem diff : ∀ᵐ x ∂μ, DifferentiableAt ℝ (g.chart x) 0 := by
  filter_upwards [g.localForm] with x l
  obtain ⟨P,U,V,a,b,h,_,k⟩ := l
  exact ((blend_diff h).const_mul 4).congr_of_eventuallyEq k

theorem measurable_dir (v : ℂ) :
    AEMeasurable (fun x => fderiv ℝ (g.chart x) 0 v) μ := by
  classical
  let Q (r : ℝ) (x : X) := r • (g.chart x (0 + r⁻¹ • v) - g.chart x 0)
  have hm : ∀ᶠ r in atTop, Measurable (Q r) := by
    have t : Tendsto (fun r : ℝ => (0 + r⁻¹ • v)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [zero_smul,zero_add] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const v
    filter_upwards [t.eventually g.measurable] with r hr
    exact (hr.sub g.measurable.self_of_nhds).const_smul r
  let A (r : ℝ) := if Measurable (Q r) then Q r else fun _ => 0
  have ha (r : ℝ) : AEMeasurable (A r) μ := by
    unfold A
    split
    · exact Measurable.aemeasurable (by assumption)
    · exact measurable_const.aemeasurable
  apply aemeasurable_of_tendsto_metrizable_ae atTop ha
  filter_upwards [g.diff] with x h
  refine (h.hasFDerivAt.lim_real v).congr' ?_
  filter_upwards [hm] with r hr
  exact congrFun (show Q r = A r from (if_pos hr).symm) x

theorem measurable_residual : AEStronglyMeasurable g.residual μ := by
  apply AEMeasurable.aestronglyMeasurable
  exact (aemeasurable_const.mul (((g.measurable_dir 1).add
    (aemeasurable_const.mul (g.measurable_dir Complex.I))).mul aemeasurable_const)).div_const _

/-- The integration by parts statement for the concrete glued section. -/
def Green (s : Lowering.DiskTests μ) : Prop :=
  ∀ t : s.tests, (∫ x, ⟪u x,Lowering.raised (s.chart t x)⟫_ℝ ∂μ) =
    ∫ x, ⟪g.residual x,(t : Lp ℂ 2 μ) x⟫_ℝ ∂μ

variable [IsFiniteMeasure μ]

theorem mem : MemLp g.residual 2 μ :=
  MemLp.of_bound g.measurable_residual (32 * 0.00000000001)
    (g.patches.mono fun _ h => h.sharp)

theorem exists_weak (s : Lowering.DiskTests μ) (h : g.Green s) :
    ∃ r : Lp ℂ 2 μ, s.toLowering.Weak u r ∧
      ∀ᵐ x ∂μ, Patch (raw x) (u x) (r x) := by
  let r := g.mem.toLp _
  have e : (r : X → ℂ) =ᵐ[μ] g.residual := g.mem.coeFn_toLp
  refine ⟨r,(s.weak_iff u r).mpr ?_,?_⟩
  · intro t
    rw [h t]
    apply integral_congr_ae
    filter_upwards [e] with x eq
    rw [eq]
  · filter_upwards [e,g.patches] with x eq k
    rw [eq]
    exact k

#print axioms patches
#print axioms exists_weak
end CenteredSection
end
end Bolza.Quasi.Weight
