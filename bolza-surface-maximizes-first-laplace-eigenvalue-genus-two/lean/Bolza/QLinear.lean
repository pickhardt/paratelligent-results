import PContour
import RealPrimitiveLine

/-! # Linear combinations of smooth closed forms in affine coordinates

Take local primitives in each chart. Their linear combinations remain
local primitives, and the period formulas hold because every summand
is integrable along a regular cycle.
-/
namespace Bolza.Geo.LocallyExact
open PC PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts Filter Topology
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

variable {α β : TangentForm}

private theorem smooth_near {f : ℂ → ℂ} {t : ℂ} (h : ContDiffAt ℝ ∞ f t) :
    ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f s := by
  have k : ContDiffAt ℝ 1 f t := h.of_le (by simp)
  filter_upwards [k.eventually (by simp)] with s hs
  exact hs.differentiableAt le_rfl

theorem zero_one : LocallyExact (fun _ => 1) 0 := by
  intro g
  exact ⟨fun _ => 0,contDiffAt_const,Eventually.of_forall (by simp)⟩

theorem sub_one (ha : LocallyExact (fun _ => 1) α) (hb : LocallyExact (fun _ => 1) β) :
    LocallyExact (fun _ => 1) (α - β) := by
  intro g
  obtain ⟨f,hf,ef⟩ := ha g
  obtain ⟨u,hu,eu⟩ := hb g
  refine ⟨fun t => f t - u t,hf.sub hu,?_⟩
  filter_upwards [ef,eu,smooth_near hf,smooth_near hu] with t ht ut df du
  intro hp v
  simp only [Pi.sub_apply,ht hp v,ut hp v,fderiv_sub df du,ContinuousLinearMap.sub_apply]

theorem add_one (ha : LocallyExact (fun _ => 1) α) (hb : LocallyExact (fun _ => 1) β) :
    LocallyExact (fun _ => 1) (α + β) := by
  intro g
  obtain ⟨f,hf,ef⟩ := ha g
  obtain ⟨u,hu,eu⟩ := hb g
  refine ⟨fun t => f t + u t,hf.add hu,?_⟩
  filter_upwards [ef,eu,smooth_near hf,smooth_near hu] with t ht ut df du
  intro hp v
  simp only [Pi.add_apply,ht hp v,ut hp v,fderiv_add df du,ContinuousLinearMap.add_apply]

theorem smul_one (ha : LocallyExact (fun _ => 1) α) (c : ℂ) :
    LocallyExact (fun _ => 1) (c • α) := by
  intro g
  obtain ⟨f,hf,ef⟩ := ha g
  have h : ContDiffAt ℝ ∞ (fun t => c * f t) g.t := contDiffAt_const.mul hf
  refine ⟨fun t => c • f t,h,?_⟩
  filter_upwards [ef,smooth_near hf] with t ht df
  intro hp v
  simp only [Pi.smul_apply,ht hp v,fderiv_const_smul df c,ContinuousLinearMap.smul_apply]

theorem integrable_one (ha : LocallyExact (fun _ => 1) α) (l : Cycle) :
    IntegrableOn (fun t => α (visit l t) (deriv l.x t)) (Set.Ioc (0:ℝ) 1) := by
  simpa only [speed,Real.sqrt_one,Complex.ofReal_one,one_mul] using ha.line_integrable l

theorem subLine (ha : LocallyExact (fun _ => 1) α) (hb : LocallyExact (fun _ => 1) β)
    (l : Cycle) :
    (∫ t in Set.Ioc (0:ℝ) 1, (α - β) (visit l t) (deriv l.x t)) =
      (∫ t in Set.Ioc (0:ℝ) 1, α (visit l t) (deriv l.x t)) -
        (∫ t in Set.Ioc (0:ℝ) 1, β (visit l t) (deriv l.x t)) := by
  exact integral_sub (ha.integrable_one l) (hb.integrable_one l)

theorem addLine (ha : LocallyExact (fun _ => 1) α) (hb : LocallyExact (fun _ => 1) β)
    (l : Cycle) :
    (∫ t in Set.Ioc (0:ℝ) 1, (α + β) (visit l t) (deriv l.x t)) =
      (∫ t in Set.Ioc (0:ℝ) 1, α (visit l t) (deriv l.x t)) +
        (∫ t in Set.Ioc (0:ℝ) 1, β (visit l t) (deriv l.x t)) := by
  exact integral_add (ha.integrable_one l) (hb.integrable_one l)

theorem smulLine (_ha : LocallyExact (fun _ => 1) α) (c : ℂ)
    (l : Cycle) :
    (∫ t in Set.Ioc (0:ℝ) 1, (c • α) (visit l t) (deriv l.x t)) =
      c * (∫ t in Set.Ioc (0:ℝ) 1, α (visit l t) (deriv l.x t)) := by
  exact integral_const_mul c _

#print axioms zero_one
#print axioms sub_one
#print axioms add_one
#print axioms smul_one
#print axioms integrable_one
#print axioms subLine
#print axioms addLine
#print axioms smulLine
end
end Bolza.Geo.LocallyExact
