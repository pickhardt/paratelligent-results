import VBank
import VVector
import URealized

/-! # Sobolev data on the fixed cut

A single realization rule applies to every field which is C² on each
closed chamber. Normal traces on the two banks are taken in the same
direction, out of the first face. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

abbrev Field := Face → ℂ → Vec

def gradient (f : ℂ → Vec) (z : ℂ) (i : Bool) :=
  (factor z : ℂ) • partialLine i f z

def hessianAt (f : ℂ → Vec) (z : ℂ) (i j : Bool) :=
  ((factor z : ℂ)^2) • (partialLine j (partialLine i f) z -
    (symbol z i j false : ℂ) • partialLine false f z -
    (symbol z i j true : ℂ) • partialLine true f z)

def traceAt (f : ℂ → Vec) (s : Wall) (b : Bool) (y : ℝ) :=
  if b then (Atlas.scale s y : ℂ) •
    _root_.deriv (fun t => f (along (pt s y) (dir s y) t)) 0
  else f (pt s y)

structure Space (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (g : ℝ) where
  domain : Domain H μ ν
  basis : VectorBasis domain.calculus g
  eval : ComplexTest.Evaluation μ domain.calculus
  hess : H →ₗ[ℝ] Faces → Bool → Bool → Vec
  second : ∀ z, Integrable (fun x => sizeSq (hess z x)) μ ∧
    (∫ x, sizeSq (hess z x) ∂μ) = ‖domain.dd z‖^2
  repr : H →ₗ[ℝ] Faces → Vec
  isometry : ∀ z, Integrable (fun x => ‖repr z x‖^2) μ ∧
    (∫ x, ‖repr z x‖^2 ∂μ) = ‖z‖^2
  inclusion : ∀ z, ∀ᵐ x ∂μ, repr (domain.u z) x = eval.val z x
  laplace : ∀ z, ∀ᵐ x ∂μ, repr (domain.lap z) x = -hess z x false false - hess z x true true
  harmonic : ∀ z, domain.calculus.global z → domain.lap z = 0 →
    ∃ v, ∀ᵐ x ∂μ, eval.val z x = v
  read : H →ₗ[ℝ] Sides → Vec
  edgeNorm : ∀ z, Integrable (fun p => ‖read z p‖^2) ν ∧
    (∫ p, ‖read z p‖^2 ∂ν) = ‖z‖^2

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : ℝ}

namespace Space
variable (a : Space H g)

def spectrum : Expansion a.domain.calculus g := a.basis.expansion

structure Represents (P : Field) (f : H) : Prop where
  value : ∀ x : Faces, a.eval.val f x = P x.1 x.2.val
  first : ∀ x : Faces, ∀ i : Bool, (if i then a.eval.dy f x else a.eval.dx f x) =
    gradient (P x.1) x.2.val i
  second : ∀ᵐ x ∂μ, ∀ i j, a.hess f x i j = hessianAt (P x.1) x.2.val i j
  left : ∀ b : Bool, ∀ᵐ p ∂ν, a.read (if b then a.domain.nl f else a.domain.left f) p =
    traceAt (P (segments.face p)) (segments.wall p) b (segments.y p)
  right : ∀ b : Bool, ∀ᵐ p ∂ν, a.read (if b then a.domain.nr f else a.domain.right f) p =
    turnBack b (traceAt (P (reflect false (segments.wall p) (segments.face p)))
      (segments.wall p) b (segments.y p))

def SmoothFields : Prop :=
  ∀ P : Field, (∀ i, ContDiff ℝ 2 (P i)) → ∃ f, a.Represents P f

theorem edge_ext {x y : H} (h : ∀ᵐ p ∂ν, a.read x p = a.read y p) : x = y := by
  have v : ∀ᵐ p ∂ν, ‖a.read (x-y) p‖^2 = (0:ℝ) := by
    filter_upwards [h] with p hp
    simp [hp]
  have b := (a.edgeNorm (x-y)).2
  rw [integral_congr_ae v,integral_zero] at b
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp b.symm))

theorem constant (h : a.SmoothFields) (v : Vec) :
    ∃ z, a.domain.calculus.global z ∧ (∀ x, a.eval.val z x = v) ∧
      (∀ x, a.eval.dx z x = 0) ∧ (∀ x, a.eval.dy z x = 0) := by
  obtain ⟨z,f⟩ := h (fun _ _ => v) (fun _ => contDiff_const)
  refine ⟨z,⟨?_,?_⟩,f.value,?_,?_⟩
  · change a.domain.left z - a.domain.right z = 0
    apply sub_eq_zero.mpr
    apply a.edge_ext
    filter_upwards [f.left false,f.right false] with p hp hq
    exact hp.trans hq.symm
  · change a.domain.nl z - a.domain.nr z = 0
    apply sub_eq_zero.mpr
    apply a.edge_ext
    filter_upwards [f.left true,f.right true] with p hp hq
    simp [traceAt,turnBack] at hp hq
    exact hp.trans hq.symm
  · intro x
    simpa [gradient,partialLine] using f.first x false
  · intro x
    simpa [gradient,partialLine] using f.first x true

#print axioms constant
end Space
end
end Klein.Stability.Tiles.Triangulation.Standard
