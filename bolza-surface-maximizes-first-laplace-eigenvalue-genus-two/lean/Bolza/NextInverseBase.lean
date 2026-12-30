import NineteenIsometry
import TwentyInverse

/-! # Reframing an inverse disk branch

The orthogonal change of frame pulls each coordinate gradient back by
the inverse linear isometry. Its Laplacian is unchanged. This handles
both orientations of the branch with the same formula. -/
namespace Bolza.Quasi.Lens
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

private theorem jet_dir (f : ℂ → ℝ) (v : ℂ) : dir v f 0 = ⟪v,(chartJet f).g⟫_ℝ := by
  have eq : v.re • (1:ℂ) + v.im • Complex.I = v := by
    simp [Complex.real_smul,Complex.re_add_im]
  have h := (congrArg (fderiv ℝ f 0) eq).symm
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  rw [dir,h,Complex.inner]
  simp [chartJet,Complex.mul_re,dir,mul_comm]

theorem AtJet.reframe {f : ℂ → ℝ} {j : Jet} (h : AtJet f j) (A : ℂ ≃ₗᵢ[ℝ] ℂ) :
    AtJet (f ∘ A) ⟨j.v,A.symm j.g,j.l⟩ := by
  have d (v : ℂ) : dir v (f ∘ A) 0 = ⟪v,A.symm j.g⟫_ℝ := by
    let L := A.toContinuousLinearEquiv.toContinuousLinearMap
    have df : DifferentiableAt ℝ f (L 0) := by
      rw [map_zero]
      exact h.1.differentiableAt (by norm_num)
    have e : dir v (f ∘ L) 0 = dir (L v) f 0 := by
      rw [dir,(df.hasFDerivAt.comp 0 L.hasFDerivAt).fderiv,map_zero]
      rfl
    rw [← A.inner_map_eq_flip,← h.2,← jet_dir]
    exact e
  obtain ⟨sm,lap⟩ := Surface.lap_frame A h.1
  refine ⟨sm,?_⟩
  have e : (chartJet (f ∘ A)).g = A.symm j.g := by
    apply Complex.ext <;> simp [chartJet,d,Complex.inner,Complex.mul_re]
  have u : (chartJet (f ∘ A)).v = j.v := by
    rw [← h.2]
    simp [chartJet]
  rw [h.2] at lap
  rw [← u,← e,← lap]

def DiskMap.reframe {W : ℂ → ℂ} {z : ℂ} (d : DiskMap W z) (A : ℂ ≃ₗᵢ[ℝ] ℂ) :
    DiskMap (W ∘ A) z where
  U := A.symm d.U
  V := A.symm d.V
  center := by rw [Function.comp_apply,map_zero,d.center]
  x := d.x.reframe A
  y := d.y.reframe A
  xx := by rw [A.symm.inner_map_map,d.xx]
  yy := by rw [A.symm.inner_map_map,d.yy]
  xy := by rw [A.symm.inner_map_map,d.xy]

#print axioms DiskMap.reframe
end
end Bolza.Quasi.Lens
