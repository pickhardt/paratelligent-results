import VSpace

/-! A real orthonormal frame converts scalar fields into the complex
eight-dimensional column. Both directions are continuous and linear. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

theorem real_dimension : Module.finrank ℝ Vec = 16 := by
  rw [← Module.finrank_mul_finrank ℝ ℂ Vec]
  norm_num [Vec,finrank_euclideanSpace_fin,Module.finrank_eq_card_basis Complex.orthonormalBasisOneI.toBasis]

def frame : OrthonormalBasis (Fin 16) ℝ Vec :=
  (stdOrthonormalBasis ℝ Vec).reindex (finCongr real_dimension)

def takeCoord (j : Fin 16) : Vec →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 16 => ℝ) j).comp frame.repr.toContinuousLinearEquiv.toContinuousLinearMap

def assemble : (Fin 16 → ℝ) →L[ℝ] Vec :=
  { toFun := fun f => frame.repr.symm ((WithLp.equiv 2 _).symm f)
    map_add' := by
      intro f g
      rw [←map_add]
      rfl
    map_smul' := by
      intro r f
      simp only [RingHom.id_apply,←map_smul]
      rfl
    cont := by
      have c : Continuous (fun f : Fin 16 → ℝ => (WithLp.equiv 2 _).symm f) :=
        (PiLp.continuous_equiv_symm 2 _)
      exact frame.repr.symm.continuous.comp c }

theorem take_assemble (j : Fin 16) (f : Fin 16 → ℝ) : takeCoord j (assemble f) = f j := by
  change frame.repr (frame.repr.symm ((WithLp.equiv 2 _).symm f)) j = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem assemble_take (v : Vec) : assemble (fun j => takeCoord j v) = v := by
  change frame.repr.symm (frame.repr v) = v
  exact frame.repr.symm_apply_apply v

theorem assemble_norm (f : Fin 16 → ℝ) : ‖assemble f‖^2 = ∑ j, (f j)^2 := by
  rw [←frame.repr.norm_map,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ => by
    change ‖takeCoord i (assemble f)‖^2 = _
    rw [take_assemble,Real.norm_eq_abs,sq_abs]

#print axioms take_assemble
#print axioms assemble_take
#print axioms assemble_norm
end
end Klein.Stability.Tiles.Triangulation.Standard
