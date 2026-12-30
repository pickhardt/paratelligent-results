import XInterior
import XPullback
import NWShear

/-! # The shear derivatives in the chamber frame

The two coordinate vectors of a conformal strip map are orthogonal
and have the same length. Their scale contains both the strip density
and the disk factor. The latter is already part of the chamber gradient. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Hurwitz

private theorem axial_linear (L : ℂ →L[ℝ] ℂ) (a : Axial) (ρ w : ℝ) :
    let v := (ρ * w) • ((a.c:ℂ) + a.s * Complex.I)
    L v = a.x ρ ((w:ℂ)*L 1) ((w:ℂ)*L Complex.I) ∧
    L (a.sign • (Complex.I * v)) = a.y ρ ((w:ℂ)*L 1) ((w:ℂ)*L Complex.I) := by
  intro v
  have t : v = (ρ * w) • (a.c • (1:ℂ) + a.s • Complex.I) := by
    simp [v,Complex.real_smul]
  have n : Complex.I * v = (ρ * w) • (a.c • Complex.I - a.s • (1:ℂ)) := by
    rw [t,mul_smul_comm,mul_add,mul_smul_comm,mul_smul_comm,Complex.I_mul_I]
    simp [sub_eq_add_neg]
  constructor
  · rw [t,map_smul,map_add,map_smul,map_smul]
    simp only [Axial.x,Complex.real_smul,Complex.ofReal_mul]
    ring
  · rw [n,map_smul,map_smul,map_sub,map_smul,map_smul]
    simp only [Axial.y,Complex.real_smul,Complex.ofReal_mul]
    ring

theorem axes_eq {P : Field} (h : ChartSmooth P) {U φ : StripPoint → ℂ}
    (x : StripPoint) (i : Fin 8) (z : Faces) (ρ : ℝ) (a : Axial)
    (d : DifferentiableAt ℝ φ x) (e : φ x = z.2.val)
    (l : ∀ᶠ t in 𝓝 x, U t = P z.1 (φ t) i)
    (dx : fderiv ℝ φ x sx = (ρ * factor z.2.val) • ((a.c:ℂ) + a.s * Complex.I))
    (dy : fderiv ℝ φ x sy = a.sign • (Complex.I * fderiv ℝ φ x sx)) :
    fderiv ℝ U x sx =
      a.x ρ (Standard.gradient (P z.1) z.2.val false i) (Standard.gradient (P z.1) z.2.val true i) ∧
    fderiv ℝ U x sy =
      a.y ρ (Standard.gradient (P z.1) z.2.val false i) (Standard.gradient (P z.1) z.2.val true i) := by
  have r := (sector_radius z.2.property).trans_lt (by norm_num : (0.301:ℝ) < 1)
  have t := (h.at_point z.1 r).differentiableAt (by norm_num)
  let p := PiLp.proj 2 (fun _ : Fin 8 => ℂ) (𝕜:=ℝ) i
  let L := p.comp (fderiv ℝ (P z.1) z.2.val)
  have f : HasFDerivAt (p ∘ P z.1) L (φ x) := by
    rw [e]
    exact p.hasFDerivAt.comp _ t.hasFDerivAt
  have m (v : StripPoint) : fderiv ℝ U x v = L (fderiv ℝ φ x v) := by
    rw [((f.comp x d.hasFDerivAt).congr_of_eventuallyEq l).fderiv]
    rfl
  have k (b : Bool) : Standard.gradient (P z.1) z.2.val b i =
      (factor z.2.val:ℂ) * L (Jet.direction b) := by
    have j : partialLine b (P z.1) z.2.val = fderiv ℝ (P z.1) z.2.val (Jet.direction b) :=
      (t.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine z.2.val (Jet.direction b)) (by simp)).deriv
    rw [Standard.gradient,j]
    rfl
  rw [m,m,dy,dx,k,k]
  exact axial_linear L a ρ (factor z.2.val)

#print axioms axes_eq

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

