import XLiftPDE
import JMFermi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Solutions on the conformal strip

One twice differentiable function supplies all six entries of a
solution. Equality across the seam is imposed on germs, so its first
derivatives are periodic as well. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}

abbrev StripPoint := ℝ × ℝ
def sx : StripPoint := (1,0)
def sy : StripPoint := (0,1)

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def secondAt (f : E → F) (x u v : E) := fderiv ℝ (fderiv ℝ f) x u v

theorem second_symm {f : E → F} {x : E} (d : ContDiffAt ℝ 2 f x) (u v : E) :
    secondAt f x u v = secondAt f x v u :=
  d.isSymmSndFDerivAt (by simp) u v

theorem axis_derivative {f : E → F} {x : E} (d : ContDiffAt ℝ 2 f x) (v : E)
    {γ : ℝ → E} {u : E} {t : ℝ} (p : HasDerivAt γ u t) (e : γ t = x) :
    HasDerivAt (fun s => fderiv ℝ f (γ s) v) (secondAt f x u v) t := by
  have d' : ContDiffAt ℝ 1 (fderiv ℝ f) x := d.fderiv_right (by norm_num)
  have k := (d'.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq t p e.symm
  exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt t k

def Seam (a : Gallery.Collar g) (U : StripPoint → F) : Prop :=
  ∀ r ∈ Set.Icc 0 a.R, ∀ᶠ x in 𝓝 ((0,r) : StripPoint), U (x.1 + a.L,x.2) = U x

theorem Seam.fderiv_eq {a : Gallery.Collar g} {U : StripPoint → F}
    (k : Seam a U) (d : ContDiff ℝ 2 U) (r : ℝ) (hr : r ∈ Set.Icc 0 a.R) :
    fderiv ℝ U (a.L,r) = fderiv ℝ U (0,r) := by
  have p : HasFDerivAt (fun x : StripPoint => x + (a.L,0)) (ContinuousLinearMap.id ℝ StripPoint)
      ((0,r) : StripPoint) := (hasFDerivAt_id (𝕜 := ℝ) _).add_const _
  have l := (d.differentiable (by norm_num) _).hasFDerivAt.comp ((0,r) : StripPoint) p
  have e : U =ᶠ[𝓝 ((0,r) : StripPoint)] U ∘ (fun x : StripPoint => x + (a.L,0)) := by
    filter_upwards [k r hr] with x hx
    change U x = U (x.1 + a.L,x.2 + 0)
    rw [add_zero,hx]
  have h := (l.congr_of_eventuallyEq e).fderiv
  simpa using h.symm
end

def traceAtPoint (U : StripPoint → ℂ) (x : StripPoint) :=
  secondAt U x sx sx + secondAt U x sy sy

def Helmholtz (a : Gallery.Collar g) (U : StripPoint → ℂ) : Prop :=
  ∀ s ∈ Set.Icc 0 a.L, ∀ r ∈ Set.Icc 0 a.R,
    traceAtPoint U (s,r) = -a.potential r * U (s,r)

private theorem x_line (s r : ℝ) : HasDerivAt (fun t => (t,r)) sx s :=
  (hasDerivAt_id' s).prodMk (hasDerivAt_const s r)

private theorem y_line (s r : ℝ) : HasDerivAt (fun t => (s,t)) sy r :=
  (hasDerivAt_const r s).prodMk (hasDerivAt_id' r)

private theorem axis_cont {U : StripPoint → ℂ} (d : ContDiff ℝ 2 U) (v : StripPoint) :
    Continuous (fun x => fderiv ℝ U x v) :=
  (d.continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem second_continuous {U : StripPoint → ℂ} (d : ContDiff ℝ 2 U)
    (v w : StripPoint) : Continuous (fun x => secondAt U x v w) := by
  have l : ContDiff ℝ 1 (fderiv ℝ U) := d.fderiv_right (by norm_num)
  exact ((l.continuous_fderiv le_rfl).clm_apply continuous_const).clm_apply continuous_const

def solution (a : Gallery.Collar g) (U : StripPoint → ℂ) (d : ContDiff ℝ 2 U)
    (k : Seam a U) (h : Helmholtz a U) : Gallery.Solution a where
  u s r := U (s,r)
  x s r := fderiv ℝ U (s,r) sx
  y s r := fderiv ℝ U (s,r) sy
  xx s r := secondAt U (s,r) sx sx
  xy s r := secondAt U (s,r) sx sy
  yy s r := secondAt U (s,r) sy sy
  cx := axis_cont d sx
  cy := axis_cont d sy
  cxy := second_continuous d sx sy
  cyy := second_continuous d sy sy
  pu r hr := by simpa using (k r hr).self_of_nhds
  px r hr := by rw [k.fderiv_eq d r hr]
  py r hr := by rw [k.fderiv_eq d r hr]
  dx s _ r _ := (d.differentiable (by norm_num) (s,r)).hasFDerivAt.comp_hasDerivAt s (x_line s r)
  dy s _ r _ := (d.differentiable (by norm_num) (s,r)).hasFDerivAt.comp_hasDerivAt r (y_line s r)
  dxx s _ r _ := axis_derivative d.contDiffAt sx (x_line s r) rfl
  dxy s _ r _ := axis_derivative d.contDiffAt sy (x_line s r) rfl
  dyx s _ r _ := by
    rw [second_symm d.contDiffAt sx sy]
    exact axis_derivative d.contDiffAt sx (y_line s r) rfl
  dyy s _ r _ := axis_derivative d.contDiffAt sy (y_line s r) rfl
  helmholtz s hs r hr := by
    have e := h s hs r hr
    unfold traceAtPoint at e
    linear_combination e

#print axioms solution
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
