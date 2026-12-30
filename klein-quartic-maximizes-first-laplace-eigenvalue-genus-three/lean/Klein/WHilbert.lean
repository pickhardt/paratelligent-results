import Mathlib.MeasureTheory.Function.L2Space
import WRead

/-! # Pointwise representatives of real square-integrable classes

A linear section of the projection to L² lets us read values with
pointwise linearity. The section is used only up to almost-everywhere
equality in all statements involving integrals. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 36000

variable {X : Type} [MeasurableSpace X]

abbrev RealL2 (m : Measure X) := Lp ℝ 2 m

private def finiteEnergy (m : Measure X) : Submodule ℝ (X → ℝ) where
  carrier := {f | MemLp f 2 m}
  zero_mem' := MemLp.zero
  add_mem' := fun {_ _} hf hg => MemLp.add hf hg
  smul_mem' := fun c _ hf => MemLp.const_smul hf c

private def project (m : Measure X) : finiteEnergy m →ₗ[ℝ] RealL2 m where
  toFun f := (show MemLp f.val 2 m from f.property).toLp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem split (m : Measure X) :
    ∃ r : RealL2 m →ₗ[ℝ] finiteEnergy m, (project m).comp r = LinearMap.id := by
  apply (project m).exists_rightInverse_of_surjective
  apply LinearMap.range_eq_top.mpr
  intro z
  exact ⟨⟨z,Lp.memLp z⟩,Lp.toLp_coeFn z (Lp.memLp z)⟩

def repL2 (m : Measure X) : RealL2 m →ₗ[ℝ] X → ℝ :=
  (finiteEnergy m).subtype.comp (split m).choose

theorem repL2_ae (m : Measure X) (z : RealL2 m) :
    ∀ᵐ x ∂m, repL2 m z x = z x := by
  let f := (split m).choose z
  have h : project m f = z := LinearMap.congr_fun (split m).choose_spec z
  let e : MemLp f.val 2 m := f.property
  have p : ⇑(project m f) =ᵐ[m] f.val := e.coeFn_toLp
  rw [h] at p
  exact p.symm

theorem innerL2 {m : Measure X} (z w : RealL2 m) :
    ⟪z,w⟫ = ∫ x, z x * w x ∂m := by
  rw [real_inner_comm,L2.inner_def]
  rfl

theorem normL2 {m : Measure X} (z : RealL2 m) :
    normData m (fun x => (z x)^2) (‖z‖^2) := by
  refine ⟨(Lp.memLp z).integrable_sq,?_⟩
  rw [←real_inner_self_eq_norm_sq,innerL2]
  simp only [sq]

theorem repL2_norm (m : Measure X) (z : RealL2 m) :
    normData m (fun x => repL2 m z x ^ 2) (‖z‖^2) := by
  have e : (fun x => repL2 m z x ^ 2) =ᵐ[m] (fun x => z x ^ 2) :=
    (repL2_ae m z).mono fun _ hx => congrArg (fun y : ℝ => y^2) hx
  exact ⟨(normL2 z).1.congr e.symm,(integral_congr_ae e).trans (normL2 z).2⟩

#print axioms repL2_ae
#print axioms innerL2
#print axioms normL2
#print axioms repL2_norm
end
end Klein.Stability.Tiles.Triangulation.Standard

