import WContinuous
import WStore
/-! A linear representative of side data which preserves all continuous traces. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

private def embedC : C(Sides,ℝ) →ₗ[ℝ] RealL2 ν :=
  (ContinuousMap.toLp 2 ν ℝ).toLinearMap

private theorem embedC_ae (f : C(Sides,ℝ)) :
    ∀ᵐ x ∂ν, embedC f x = f x :=
  ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν f

variable [Measure.IsOpenPosMeasure ν]

private theorem inverse_exists : ∃ l : RealL2 ν →ₗ[ℝ] C(Sides,ℝ), l.comp embedC = LinearMap.id :=
  embedC.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (ContinuousMap.toLp_injective (p:=2) (𝕜:=ℝ) ν))

private def projectionC : RealL2 ν →ₗ[ℝ] C(Sides,ℝ) := inverse_exists.choose

def edgeRep : RealL2 ν →ₗ[ℝ] Sides → ℝ where
  toFun z := fun x => projectionC z x + repL2 ν (z - embedC (projectionC z)) x
  map_add' z w := by
    funext x
    simp only [map_add,add_sub_add_comm,Pi.add_apply,ContinuousMap.add_apply]
    ring
  map_smul' r z := by
    funext x
    simp only [map_smul,←smul_sub,Pi.smul_apply,ContinuousMap.smul_apply,RingHom.id_apply,
      smul_add]

theorem edgeRep_ae (z : RealL2 ν) :
    ∀ᵐ x ∂ν, edgeRep z x = z x := by
  filter_upwards [repL2_ae ν (z - embedC (projectionC z)),Lp.coeFn_sub z (embedC (projectionC z)),
    embedC_ae (projectionC z)] with x hr hs he
  change projectionC z x + repL2 ν (z - embedC (projectionC z)) x = z x
  rw [hr,hs,Pi.sub_apply,he,add_sub_cancel]

theorem edgeRep_eq (z : RealL2 ν) {f : Sides → ℝ} (c : Continuous f)
    (h : ∀ᵐ x ∂ν, z x = f x) : edgeRep z = f := by
  let u : C(Sides,ℝ) := ⟨f,c⟩
  have e : z = embedC u := Lp.ext ((show ⇑z =ᵐ[ν] ⇑u from h).trans
    (show ⇑u =ᵐ[ν] ⇑(embedC u) from Filter.EventuallyEq.symm (embedC_ae u)))
  have p : projectionC (embedC u) = u := LinearMap.congr_fun inverse_exists.choose_spec u
  subst z
  funext x
  change projectionC (embedC u) x + repL2 ν (embedC u - embedC (projectionC (embedC u))) x = u x
  rw [p,sub_self,map_zero,Pi.zero_apply,add_zero]

#print axioms edgeRep_ae
#print axioms edgeRep_eq
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
