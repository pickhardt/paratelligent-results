import VBroken
import VSpan

/-! The global Laplacian acts componentwise and commutes with the
isometries of the tiled surface. Restricting to the identity symmetry
gives the postcomposition law on a single eigenspace. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

def moveFace (k : Symmetry.G) (x : Faces) : Faces := ((slides.rel k).symm x.1,x.2)

theorem move_zero (x : Faces) : moveFace 0 x = x := by
  refine Prod.ext ?_ rfl
  change (Symmetry.Projective.relative 0).symm x.1 = x.1
  exact (Equiv.symm_apply_eq _).mpr (Symmetry.Projective.start x.1).symm

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : ℝ}

namespace Space
variable (a : Space H g)

def Covariance : Prop :=
  ∀ k (L : Vec →L[ℝ] Vec) z, a.domain.calculus.global z →
    ∃ w, a.domain.calculus.global w ∧
      (∀ x, a.eval.val w (moveFace k x) = L (a.eval.val z x)) ∧
      (∀ᵐ x ∂μ, a.repr (a.domain.lap w) (moveFace k x) = L (a.repr (a.domain.lap z) x))

theorem post (c : a.Covariance) (z : H) (hz : a.domain.calculus.global z)
    (e : a.domain.lap z = g • a.domain.u z) (L : Vec →L[ℝ] Vec) :
    ∃ w, a.domain.calculus.global w ∧ a.domain.lap w = g • a.domain.u w ∧
      ∀ x, a.eval.val w x = L (a.eval.val z x) := by
  obtain ⟨w,hw,q,r⟩ := c 0 L z hz
  simp only [move_zero] at q r
  refine ⟨w,hw,?_,q⟩
  let v := a.domain.lap w - g • a.domain.u w
  have p : ∀ᵐ x ∂μ, ‖a.repr v x‖^2 = (0:ℝ) := by
    filter_upwards [r,a.inclusion z,a.inclusion w] with x hx j l
    simp only [v,map_sub,Pi.sub_apply,map_smul,Pi.smul_apply,hx,e,j,l,q,sub_self,
      norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
  have h := (a.isometry v).2
  rw [integral_congr_ae p,integral_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))

theorem natural (c : a.Covariance) (s : a.SmoothFields) (h : Constants μ a.spectrum a.repr) :
    (s.triangulate h).Natural slides := by
  intro k z d
  exact c k ((rho k).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ) z d

#print axioms post
#print axioms natural
end Space
end
end Klein.Stability.Tiles.Triangulation.Standard
