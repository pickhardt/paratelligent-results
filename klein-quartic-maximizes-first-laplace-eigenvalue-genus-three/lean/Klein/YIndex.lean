import YVector

/-! # Recovering the weak kernel from a real cokernel bound

The twelve normalized fields remain independent as L² classes since
area has full support on each chamber. Tensor integration by parts puts
all of them in the orthogonal complement of the range. An upper bound on
its dimension therefore supplies regular representatives. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric ComplexColumn
variable {u : UpperUniformization} {g : ℝ}
open ComplexTest

def obstruction {b : HilbertBasis ℕ ℝ Bulk} {levels : ℕ → ℝ} (e : Energy b levels) :
    Submodule ℝ TensorL where
  carrier := {t | ∀ v, ⟪t,e.D v⟫ = 0}
  zero_mem' := fun _ => inner_zero_left _
  add_mem' {x y} hx hy v := by rw [inner_add_left,hx v,hy v,add_zero]
  smul_mem' c x hx v := by rw [real_inner_smul_left,hx v,mul_zero]

section
attribute [local instance] faces_full
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {a : Triangulation H μ ν g} (d : Seed a)

private def toContinuousSeed : Parts →ₗ[ℝ] C(Faces,ℂ) where
  toFun z := ⟨d.field z,d.continuous_field z⟩
  map_add' x y := ContinuousMap.ext fun q => congrFun (map_add d.fieldMap x y) q
  map_smul' c z := ContinuousMap.ext fun q => congrFun (map_smul d.fieldMap c z) q

private def seedTensor : Parts →ₗ[ℝ] TensorL :=
  (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp (toContinuousSeed d)

private theorem seed_ae (z : Parts) :
    seedTensor d z =ᵐ[μ] d.field z :=
  ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (toContinuousSeed d z)

private theorem seed_injective : Function.Injective (seedTensor d) := by
  intro x y h
  have e : toContinuousSeed d x = toContinuousSeed d y :=
    ContinuousMap.toLp_injective (p:=2) (𝕜:=ℝ) μ h
  exact d.fieldMap_injective (congrArg (fun f : C(Faces,ℂ) => ⇑f) e)

end

theorem index_kernel (s : ScalarInputs u g) (e : VectorEnergy s) (J : e.V → Faces → Gauge.Flow)
    (coeff : ∀ v, e.D v =ᵐ[μ] fun x => Gauge.strain (J v x))
    (tensor : ∀ v, TensorLaw (generator s).seed.disks (J v))
    (finite : FiniteDimensional ℝ (obstruction e)) (bound : Module.finrank ℝ (obstruction e) ≤ 12) :
    ∀ t : TensorL, (∀ v, ⟪t,e.D v⟫ = 0) →
      ∃ h ∈ harmonicSpace (generator s).seed.disks, t =ᵐ[μ] h := by
  let d := (generator s).seed
  have le : LinearMap.range (seedTensor d) ≤ obstruction e := by
    rintro _ ⟨z,rfl⟩ v
    rw [real_inner_comm,L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) ((tensor v).zero (d:=d) z)
    filter_upwards [coeff v,seed_ae d z] with x hx hy
    rw [hx,hy]
  have eq : LinearMap.range (seedTensor d) = obstruction e := by
    apply Submodule.eq_of_le_of_finrank_le le
    rw [LinearMap.finrank_range_of_inj (seed_injective d)]
    simpa [Parts,Symmetry.Vec,Symmetry.V,Module.finrank_prod] using bound
  intro t h
  have mem : t ∈ obstruction e := h
  rw [←eq] at mem
  obtain ⟨z,rfl⟩ := mem
  exact ⟨d.field z,d.mem z,seed_ae d z⟩

#print axioms index_kernel
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
