import NaturalForm

/-! The source loops become ordinary C¹ arcs in target parameters.
The derivative of a local primitive along such an arc agrees with
the pointwise integrand computed in the source unit frame. -/
namespace Bolza.Geo.Natural
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge Filter Topology Quintic
noncomputable section
set_option maxHeartbeats 1350000
variable {q : Quintic} {g : ℂ → ℂ} (A : Potentials q g)
    (f : base.Curve ≃ₜ q.Curve) (sm : SmoothMap q f)
    (ρ : Point → ℝ) (hp : ∀ p, 0 < ρ p)

def along (v : Cycle) : ℝ → q.Curve := image f ∘ visit v

theorem along_closed (v : Cycle) : along f v 1 = along f v 0 := by
  simp only [along, Function.comp_apply, visit_closed]

theorem along_loop (v : Cycle) : (fun t : unitInterval => along f v t)
    = f ∘ base.loop v.x v.y := by
  funext t
  simp only [along, Function.comp_apply, image, visit, Equiv.symm_apply_apply]
  rfl

include sm in
theorem along_arc (v : Cycle) : Arc (along f v) := by
  intro t ht
  refine ⟨paramX f (visit v t),v.x,?_,v.diff,v.smooth,(visit_local v t ht).fun_comp (image f)⟩
  have e := paramX_smooth f sm _ (visit_regular v t ht)
  rwa [visit_x v t ht] at e

include sm hp in
theorem Potentials.along_line (v : Cycle) :
    line ρ v (A.form f ρ) =
      ∫ t in Set.Ioc (0:ℝ) 1, deriv (A.F (along f v t) ∘ along f v) t := by
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have k := Set.Ioc_subset_Icc_self ht
  have ne : (Real.sqrt (ρ (visit v t)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp _)).ne'
  have d := (A.X_diff f sm _ (visit_regular v t k)).hasFDerivAt
  have e : A.F (along f v t) ∘ along f v =ᶠ[𝓝 t] A.X f (visit v t) ∘ v.x :=
    (visit_local v t k).fun_comp (A.F (along f v t) ∘ image f)
  have chain := d.comp_hasDerivAt_of_eq t (v.diff t k).hasDerivAt (visit_x v t k)
  change A.form f ρ (visit v t) (speed ρ v t) = deriv (A.F (along f v t) ∘ along f v) t
  rw [form,speed,mul_div_cancel_left₀ _ ne,e.deriv_eq,chain.deriv]

#print axioms along_arc
#print axioms Potentials.along_line
end
end Bolza.Geo.Natural
