import WHilbert
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! A linear section of the quotient to L² can be chosen to agree
pointwise with all continuous representatives on a space of full support.
Its values on a complementary vector space are used only up to null sets. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

private def embedC : C(Faces,ℝ) →ₗ[ℝ] RealL2 μ :=
  (ContinuousMap.toLp 2 μ ℝ).toLinearMap

private theorem embedC_ae (f : C(Faces,ℝ)) :
    ∀ᵐ x ∂μ, embedC f x = f x :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f

variable [Measure.IsOpenPosMeasure μ]

private theorem inverse_exists : ∃ l : RealL2 μ →ₗ[ℝ] C(Faces,ℝ), l.comp embedC = LinearMap.id :=
  embedC.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (ContinuousMap.toLp_injective (p:=2) (𝕜:=ℝ) μ))

private def projectionC : RealL2 μ →ₗ[ℝ] C(Faces,ℝ) := inverse_exists.choose

def continuousRep : RealL2 μ →ₗ[ℝ] Faces → ℝ where
  toFun z := fun x => projectionC z x + repL2 μ (z - embedC (projectionC z)) x
  map_add' z w := by
    funext x
    simp only [map_add,add_sub_add_comm,Pi.add_apply,ContinuousMap.add_apply]
    ring
  map_smul' r z := by
    funext x
    simp only [map_smul,←smul_sub,Pi.smul_apply,ContinuousMap.smul_apply,RingHom.id_apply,
      smul_add]

theorem continuousRep_ae (z : RealL2 μ) :
    ∀ᵐ x ∂μ, continuousRep z x = z x := by
  filter_upwards [repL2_ae μ (z - embedC (projectionC z)),Lp.coeFn_sub z (embedC (projectionC z)),
    embedC_ae (projectionC z)] with x hr hs he
  change projectionC z x + repL2 μ (z - embedC (projectionC z)) x = z x
  rw [hr,hs,Pi.sub_apply,he,add_sub_cancel]

theorem continuousRep_eq (z : RealL2 μ) {f : Faces → ℝ} (c : Continuous f)
    (h : ∀ᵐ x ∂μ, z x = f x) : continuousRep z = f := by
  let u : C(Faces,ℝ) := ⟨f,c⟩
  have e : z = embedC u := Lp.ext ((show ⇑z =ᵐ[μ] ⇑u from h).trans
    (show ⇑u =ᵐ[μ] ⇑(embedC u) from Filter.EventuallyEq.symm (embedC_ae u)))
  have p : projectionC (embedC u) = u := LinearMap.congr_fun inverse_exists.choose_spec u
  subst z
  funext x
  change projectionC (embedC u) x + repL2 μ (embedC u - embedC (projectionC (embedC u))) x = u x
  rw [p,sub_self,map_zero,Pi.zero_apply,add_zero]

#print axioms continuousRep_ae
#print axioms continuousRep_eq
end
end Klein.Stability.Tiles.Triangulation.Standard
