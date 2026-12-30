import JMFlux
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! # The axial current in conformal coordinates on a hyperbolic collar

Take arclength s at the core and conformal transverse distance r. Then
the metric is ρ(r)²(ds² + dr²). For eigenfunctions u and v at energy g,
contract the negative of the polarized stress with ∂s and include area
density. In these coordinates the divergence cancels using only the
coordinate PDE and equality of the mixed derivatives.
-/
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

namespace Gallery
open Set

structure Collar (g : ℝ) where
  L : ℝ
  R : ℝ
  length : 0 < L
  width : 0 < R
  density : ℝ → ℝ
  cutoff : ℝ → ℂ
  rate : ℝ → ℂ
  left : cutoff 0 = 1
  right : cutoff R = 0
  diff : ∀ r ∈ Icc 0 R, HasDerivAt cutoff (rate r) r
  smooth : Continuous rate

variable {g : ℝ}

def Collar.potential (a : Collar g) (r : ℝ) : ℂ := g * (a.density r)^2

abbrev Field := ℝ → ℝ → ℂ

structure Solution (a : Collar g) where
  u : Field
  x : Field
  y : Field
  xx : Field
  xy : Field
  yy : Field
  cx : Continuous (Function.uncurry x)
  cy : Continuous (Function.uncurry y)
  cxy : Continuous (Function.uncurry xy)
  cyy : Continuous (Function.uncurry yy)
  pu : ∀ r ∈ Icc 0 a.R, u a.L r = u 0 r
  px : ∀ r ∈ Icc 0 a.R, x a.L r = x 0 r
  py : ∀ r ∈ Icc 0 a.R, y a.L r = y 0 r
  dx : ∀ s ∈ Icc 0 a.L, ∀ r ∈ Icc 0 a.R, HasDerivAt (fun t => u t r) (x s r) s
  dy : ∀ s ∈ Icc 0 a.L, ∀ r ∈ Icc 0 a.R, HasDerivAt (u s) (y s r) r
  dxx : ∀ s ∈ Icc 0 a.L, ∀ r ∈ Icc 0 a.R, HasDerivAt (fun t => x t r) (xx s r) s
  dxy : ∀ s ∈ Icc 0 a.L, ∀ r ∈ Icc 0 a.R, HasDerivAt (fun t => y t r) (xy s r) s
  dyx : ∀ s ∈ Icc 0 a.L, ∀ r ∈ Icc 0 a.R, HasDerivAt (x s) (xy s r) r
  dyy : ∀ s ∈ Icc 0 a.L, ∀ r ∈ Icc 0 a.R, HasDerivAt (y s) (yy s r) r
  helmholtz : ∀ s ∈ Icc 0 a.L, ∀ r ∈ Icc 0 a.R,
    xx s r = - yy s r - a.potential r * u s r

namespace Solution
variable {a : Collar g} (f h : Solution a)

private theorem derivative {j : ℝ → ℂ} {t : ℝ} {w : ℂ} (p : HasDerivAt j w t) :
    HasDerivAt (fun z => conj (j z)) (conj w) t :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t p

def dual : Solution a where
  u s r := conj (f.u s r)
  x s r := conj (f.x s r)
  y s r := conj (f.y s r)
  xx s r := conj (f.xx s r)
  xy s r := conj (f.xy s r)
  yy s r := conj (f.yy s r)
  cx := Complex.conjCLE.continuous.comp f.cx
  cy := Complex.conjCLE.continuous.comp f.cy
  cxy := Complex.conjCLE.continuous.comp f.cxy
  cyy := Complex.conjCLE.continuous.comp f.cyy
  pu r hr := congrArg conj (f.pu r hr)
  px r hr := congrArg conj (f.px r hr)
  py r hr := congrArg conj (f.py r hr)
  dx s hs r hr := derivative (f.dx s hs r hr)
  dy s hs r hr := derivative (f.dy s hs r hr)
  dxx s hs r hr := derivative (f.dxx s hs r hr)
  dxy s hs r hr := derivative (f.dxy s hs r hr)
  dyx s hs r hr := derivative (f.dyx s hs r hr)
  dyy s hs r hr := derivative (f.dyy s hs r hr)
  helmholtz := by
    intro s hs r hr
    simp [f.helmholtz s hs r hr,Collar.potential]

def flow : Current where
  L := a.L
  R := a.R
  length := a.length
  width := a.width
  cutoff := a.cutoff
  rate := a.rate
  left := a.left
  right := a.right
  diff := a.diff
  smooth := a.smooth
  P := fun s r => f.x s r * h.y s r + f.y s r * h.x s r
  Q := fun s r => f.x s r * h.x s r - f.y s r * h.y s r +
    a.potential r * (f.u s r * h.u s r)
  D := fun s r => (f.xy s r * h.y s r + f.x s r * h.yy s r) +
    (f.yy s r * h.x s r + f.y s r * h.xy s r)
  continuous := ((f.cxy.mul h.cy).add (f.cx.mul h.cyy)).add
    ((f.cyy.mul h.cx).add (f.cy.mul h.cxy))
  periodic := by
    intro r hr
    rw [f.px r hr,h.px r hr,f.py r hr,h.py r hr,f.pu r hr,h.pu r hr]
  normal := by
    intro s hs r hr
    exact ((f.dyx s hs r hr).mul (h.dyy s hs r hr)).add
      ((f.dyy s hs r hr).mul (h.dyx s hs r hr))
  axial := by
    intro s hs r hr
    have z := (((f.dxx s hs r hr).mul (h.dxx s hs r hr)).sub
      ((f.dxy s hs r hr).mul (h.dxy s hs r hr))).add
      (((f.dx s hs r hr).mul (h.dx s hs r hr)).const_mul (a.potential r))
    convert z using 1
    rw [f.helmholtz s hs r hr,h.helmholtz s hs r hr]
    ring

theorem regular : Continuous (Function.uncurry (f.flow h).P) :=
  (f.cx.mul h.cy).add (f.cy.mul h.cx)

theorem boundary : (f.flow h).shear = (f.flow h).period 0 :=
  (f.flow h).boundary (f.regular h)

#print axioms boundary
end Solution
end Gallery
end
end Klein.Stability
