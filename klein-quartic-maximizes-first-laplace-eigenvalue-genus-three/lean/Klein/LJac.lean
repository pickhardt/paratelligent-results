import LFermi
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

namespace Fermi
open Face
variable {l ell : ℝ} {i : ℕ} (r : Bool) (j : Fin 8)

def radialD (A : Plane →L[ℝ] ℝ) (x : ℝ) :=
  (1/(2*root x)) • (x • A + x • A)

def change (l : ℝ) (i : ℕ) (r : Bool) (j : Fin 8) (p : Plane) : Plane →L[ℝ] Plane :=
  let x := coord r i p.1
  let y := t l j p.2
  (Face.slope r D₁).prod (root x • (cosh y • ((l/8) • D₂)) +
    sinh y • radialD (Face.slope r D₁) x)

theorem derivative (p : Plane) : HasFDerivAt (map l i r j) (change l i r j p) p := by
  have a : HasFDerivAt (fun p : Plane => coord r i p.1) (Face.slope r D₁) p := by
    simp only [coord,Axis.dist,div_eq_inv_mul,Face.slope]
    exact ((hasFDerivAt_fst.const_add _).const_mul _).const_mul _
  have b : HasFDerivAt (fun p : Plane => t l j p.2) ((l/8) • D₂) p :=
    (hasFDerivAt_snd.const_add _).const_mul _
  have d : HasFDerivAt (fun p : Plane => root (coord r i p.1))
      (radialD (Face.slope r D₁) (coord r i p.1)) p := by
    simp only [root,radialD,sq]
    apply ((a.mul a).const_add (1:ℝ)).sqrt
    exact (add_pos_of_pos_of_nonneg one_pos (mul_self_nonneg _)).ne'
  exact a.prodMk (d.mul b.sinh)

def patch (hl : l/2 ∈ box) (he : 3.92932 < ell) (hi : i ∈ Finset.range 15) : Patch ell where
  φ := map l i r j
  smooth p := (derivative r j p).differentiableAt
  injective := (injective r j (by linarith only [hl.1])).injOn
  small := small r j hl he hi

theorem jacobian (hl : l/2 ∈ box) (he : 3.92932 < ell) (hi : i ∈ Finset.range 15)
    (p : Plane) : (patch r j hl he hi).jacobian p = l/48 := by
  have det : (change l i r j p).det = (sign r:ℝ) * (l/48) *
      (root (coord r i p.1)*cosh (t l j p.2)) := by
    rw [det_apply]
    simp [change,D₁,D₂,Face.slope,radialD]
    ring
  have hl' : 0 < l := by linarith only [hl.1]
  have v := mul_pos (pos (coord r i p.1)) (cosh_pos (t l j p.2))
  unfold Patch.jacobian
  dsimp only [patch]
  rw [(derivative r j p).fderiv,det,density_eq,map,time_eq,abs_mul,
    abs_of_pos v,abs_mul,show |(sign r:ℝ)| = 1 by cases r <;> norm_num [sign],
    abs_of_pos (by positivity : 0 < l/48),one_mul]
  field_simp
  ring

variable {X : Type} [MeasurableSpace X] {μ : Measure X} (u : Projection μ ell)

theorem rectangle (hl : l/2 ∈ box) (he : 3.92932 < ell) (hi : i ∈ Finset.range 15)
    {h : ℝ → ℝ} (ch : Continuous h) :
    (∫ x, (patch r j hl he hi).push u (fun p => h p.1) x ∂μ) =
      (∫ x, h x ∂unitMeasure)*(l/48) := by
  rw [Patch.integrate (patch r j hl he hi) u (h:=fun p => h p.1) (ch.comp continuous_fst)]
  simp only [jacobian,Function.comp_apply]
  unfold square
  rw [integral_prod_mul h (fun _ : ℝ => l/48),integral_const]
  simp [unitMeasure,Measure.real,Real.volume_Icc]
#print axioms rectangle

end Fermi
end Patches
end
end Klein.Spline.Deck
