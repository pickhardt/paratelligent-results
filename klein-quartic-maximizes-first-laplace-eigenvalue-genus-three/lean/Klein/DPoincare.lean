import DBall
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! # Comparison with Mathlib's Poincaré half-plane

The forward map uses the two null coordinates t ± x.
The quotient charts therefore give actual isometries to balls
with Mathlib's standard hyperbolic distance.
-/

namespace Klein.Hexagonal
open Real UnitVector
open scoped UpperHalfPlane
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

def hyperboloid (z : ℍ) : UnitVector where
  time := (z.re^2 + z.im^2 + 1) / (2*z.im)
  x := (z.re^2 + z.im^2 - 1) / (2*z.im)
  y := z.re / z.im
  positive := by positivity
  norm := by
    field_simp [z.im_ne_zero]
    ring

theorem hyperboloid_pair (z w : ℍ) :
    (hyperboloid z).pair (hyperboloid w) = cosh (dist z w) := by
  rw [UpperHalfPlane.cosh_dist']
  simp only [hyperboloid,pair]
  field_simp [z.im_ne_zero,w.im_ne_zero]
  ring

theorem hyperboloid_isometry : Isometry hyperboloid := by
  apply Isometry.of_dist_eq
  intro z w
  rw [plane_dist,hyperboloid_pair,inverse_cosh dist_nonneg]

theorem null_pos (p : UnitVector) : 0 < p.time - p.x :=
  sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) p.timelike)

def poincare (p : UnitVector) : ℍ :=
  ⟨⟨p.y / (p.time - p.x),1 / (p.time - p.x)⟩,one_div_pos.mpr (null_pos p)⟩

theorem hyperboloid_poincare (p : UnitVector) : hyperboloid (poincare p) = p := by
  have h := (null_pos p).ne'
  have a : (poincare p).re = p.y / (p.time - p.x) := rfl
  have b : (poincare p).im = 1 / (p.time - p.x) := rfl
  apply vector_ext <;> simp only [hyperboloid,a,b] <;> field_simp [h]
  all_goals linear_combination -(p.time-p.x) * p.norm

def planeEquiv : UnitVector ≃ᵢ ℍ where
  toFun := poincare
  invFun := hyperboloid
  left_inv := hyperboloid_poincare
  right_inv z := hyperboloid_isometry.injective (hyperboloid_poincare _)
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [← hyperboloid_isometry.dist_eq (poincare p) (poincare q),
      hyperboloid_poincare,hyperboloid_poincare]

def planeBall (o : UnitVector) (r : ℝ) :
    ↥(Metric.ball o r) ≃ᵢ ↥(Metric.ball (planeEquiv o) r) where
  toFun z := ⟨planeEquiv z.val,by
    rw [Metric.mem_ball,planeEquiv.dist_eq]
    exact z.property⟩
  invFun w := ⟨planeEquiv.symm w.val,by
    rw [Metric.mem_ball,← planeEquiv.dist_eq,planeEquiv.apply_symm_apply]
    exact w.property⟩
  left_inv _ := Subtype.ext (planeEquiv.symm_apply_apply _)
  right_inv _ := Subtype.ext (planeEquiv.apply_symm_apply _)
  isometry_toFun := Isometry.of_dist_eq fun _ _ => planeEquiv.dist_eq _ _

theorem HyperbolicAt.poincare {Y : Type} [MetricSpace Y] {y : Y} (h : HyperbolicAt y) :
    ∃ (z : ℍ) (r : ℝ) (_ : 0 < r)
      (e : ↥(Metric.ball y r) ≃ᵢ ↥(Metric.ball z r)),
      ∀ hy : y ∈ Metric.ball y r, (e ⟨y,hy⟩).val = z := by
  obtain ⟨o,r,hr,e,k⟩ := h
  exact ⟨planeEquiv o,r,hr,e.trans (planeBall o r),fun hy => congrArg planeEquiv (k hy)⟩

#print axioms planeEquiv
#print axioms HyperbolicAt.poincare
end
end Klein.Hexagonal
