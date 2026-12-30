import HTPoint
import HTIntegrals

/-! A crossing is divided into four quadrants in X = sinh(t), Y = sinh(v).
Each sign contributes twice. We integrate on rescaled unit squares.
The denominator is 6² times the two normalization factors. -/
namespace Klein.Spline
open MeasureTheory Real Set Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 24000

def sign (flip : Bool) : ℤ := if flip then -1 else 1
def tile (i j : ℕ) (flip : Bool) (c : ℝ) :=
  (∫ p, weight (F i) (K j) p * (2 / √(rad i j (sign flip) c p)) ∂square) /
    (36*10^14*26779329066)
def J (c : ℝ) := ∑ i ∈ range 15, ∑ j ∈ range 15, (tile i j false c + tile i j true c)

theorem rad_pos (i j : ℕ) (flip : Bool) {c : ℝ} (hc : 0.735 ≤ c) (hu : c ≤ 0.85)
    (p : ℝ × ℝ) : 0 < rad i j (sign flip) c p := by
  have e : ((sign flip : ℤ):ℝ)^2 = 1 := by cases flip <;> norm_num [sign]
  have q : 0 < 1-c^2 := by nlinarith
  have k := mul_nonneg q.le (sq_nonneg ((j:ℝ)+p.2))
  have t := sq_nonneg ((i:ℝ)+p.1 + (sign flip:ℝ)*c*((j:ℝ)+p.2))
  unfold rad
  linarith only [q,k,t,congrArg (fun x : ℝ => x*c^2*((j:ℝ)+p.2)^2) e]

theorem tile_lower {i j : ℕ} (hi : i ∈ range 15) (hj : j ∈ range 15) (flip : Bool)
    {c : ℝ} (hc : 0.735 ≤ c) (hu : c ≤ 0.85) :
    (block i j flip).ev (c-0.79) / scale ≤ tile i j flip c := by
  let r := (line i j flip).atCos c
  let e := sign flip
  have R : Continuous (rad i j e c) := by unfold rad; fun_prop
  have W : Continuous (weight (F i) (K j)) := by unfold weight Quad.ev; fun_prop
  have H := ok2 (W.mul (continuous_const.sub (continuous_const.mul R)) :
    Continuous (fun p => weight (F i) (K j) p * (3*r-r^3*rad i j e c p)))
  have U := ok2 (W.mul (continuous_const.div (Real.continuous_sqrt.comp R)
    (fun p => (Real.sqrt_pos.mpr (rad_pos i j flip hc hu p)).ne')) :
    Continuous (fun p => weight (F i) (K j) p * (2 / √(rad i j e c p))))
  have a := integral_mono_ae H U (by
    unfold square unitMeasure
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
    have v := mul_nonneg (positive (shape hi).1 hp.1) (positive (shape hj).2.1 hp.2)
    exact mul_le_mul_of_nonneg_left (tangent (line_pos hi hj flip hc hu)
      (rad_pos i j flip hc hu p)) v)
  rw [tangent_int,rad_int] at a
  unfold block tile
  rw [poly]
  exact div_le_div_of_nonneg_right a (by positivity)

theorem crossing {c : ℝ} (hc : 0.735 ≤ c) (hu : c ≤ 0.85) : cubic c ≤ J c := by
  refine (cert hc hu).trans ?_
  rw [evalAll,Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [add_div]
  exact add_le_add (tile_lower hi hj false hc hu) (tile_lower hi hj true hc hu)

#print axioms crossing
end
end Klein.Spline
