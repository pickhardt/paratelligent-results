import VSpace
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! # A radial pole for the fixed disk chamber

Use w = 1/10 + i/50. Its hyperboloid coordinates are
(1263,250,50)/1237. The three side weights are the contractions
with the corresponding spacelike unit normals. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

open Hurwitz Atlas Klein.Column
namespace Radial

def w : ℂ := ⟨1/10,1/50⟩
def c : ℝ := 1263/1237
def a : ℝ := 250/1237
def b : ℝ := 50/1237

theorem norm_w : ‖w‖^2 = 13/1250 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  norm_num [w]

theorem w_mem : w ∈ sector := by
  have r : ‖w‖ < 1 := by nlinarith only [norm_w,norm_nonneg w]
  refine ⟨r,by norm_num [w],?_,?_⟩
  · change cos t₀ * (1/50) ≤ sin t₀ * (1/10)
    linarith only [ct.2,st.1]
  · rw [norm_w,radial_sq]
    change 2 * (1/10) ≤ _
    linarith only [heightD.1]

def ratio (z : ℂ) := ‖z-w‖^2 / ((1-‖z‖^2)*(1-‖w‖^2))
def radius (z : ℂ) := 2*arsinh (√(ratio z))

theorem ratio_nonneg {z : ℂ} (h : ‖z‖ < 1) : 0 ≤ ratio z := by
  unfold ratio
  rw [norm_w]
  have d : 0 < 1-‖z‖^2 := by nlinarith only [norm_nonneg z,h]
  exact div_nonneg (sq_nonneg _) (mul_nonneg d.le (by norm_num))

theorem radius_bounds {z : ℂ} (h : z ∈ sector) : 0 ≤ radius z ∧ radius z ≤ 1 := by
  have r := sector_radius h
  have u : ‖w‖ ≤ 0.103 := by nlinarith only [norm_w,norm_nonneg w]
  have d : 0 < 1-‖z‖^2 := by nlinarith only [norm_nonneg z,r]
  have sm : ratio z ≤ (1/2:ℝ)^2 := by
    unfold ratio
    rw [norm_w]
    apply (div_le_iff₀ (mul_pos d (by norm_num : (0:ℝ) < 1-13/1250))).mpr
    have e : ‖z-w‖ ≤ 0.404 := by linarith only [norm_sub_le z w,r,u]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) e 2,pow_le_pow_left₀ (norm_nonneg _) r 2]
  have k := (sqrt_le_iff.mpr ⟨by norm_num,sm⟩ : √(ratio z) ≤ 1/2)
  have j : arsinh (√(ratio z)) ≤ 1/2 := by
    rw [←sinh_le_sinh,sinh_arsinh]
    exact k.trans (self_le_sinh_iff.mpr (by norm_num))
  exact ⟨mul_nonneg (by norm_num) (arsinh_nonneg_iff.mpr (sqrt_nonneg _)),by
    unfold radius; linarith only [j]⟩

def weight (s : Wall) : ℝ :=
  if s = 0 then a*sin t₀-b*cos t₀ else if s = 1 then b else (c-a*ht)/geoRad

theorem weight_small (s : Wall) : 1/50 ≤ weight s := by
  fin_cases s
  · change 1/50 ≤ a*sin t₀-b*cos t₀
    unfold a b
    linarith only [st.1,ct.2]
  · change 1/50 ≤ b
    norm_num [b]
  · change 1/50 ≤ (c-a*ht)/geoRad
    apply (le_div_iff₀ (show 0 < geoRad by linarith only [geoRadius.1])).mpr
    unfold c a
    linarith only [height.2,geoRadius.2]

theorem wall_lower (s : Wall) : 1/100 ≤ arsinh (weight s) := by
  rw [←sinh_le_sinh,sinh_arsinh]
  refine le_trans ?_ (weight_small s)
  rw [sinh_eq]
  have u : exp (1/100) ≤ 100/99 := by
    apply le_trans (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))
    norm_num
  linarith only [u,add_one_le_exp (-(1/100:ℝ))]

end Radial

def pole : Pole Faces Sides where
  r x := Radial.radius x.2.val
  d y := arsinh (Radial.weight (segments.wall y))
  diameter x := Radial.radius_bounds x.2.property
  inside y := Radial.wall_lower (segments.wall y)

theorem pole_continuous : Continuous pole.r := by
  have p : Continuous (fun x : Faces => x.2.val) := continuous_subtype_val.comp continuous_snd
  change Continuous (fun x : Faces => 2*arsinh (√(Radial.ratio x.2.val)))
  apply continuous_const.mul
  apply continuous_arsinh.comp
  apply Continuous.sqrt
  unfold Radial.ratio
  refine ((p.sub continuous_const).norm.pow 2).div
    ((continuous_const.sub (p.norm.pow 2)).mul continuous_const) ?_
  intro x
  rw [Radial.norm_w]
  exact mul_ne_zero (by nlinarith only [x.2.property.1,norm_nonneg x.2.val]) (by norm_num)

theorem pole_measurable : Measurable pole.r := pole_continuous.measurable

#print axioms Radial.w_mem
#print axioms pole
#print axioms pole_measurable
end
end Klein.Stability.Tiles.Triangulation.Standard
