import NTMetric
/-! Pulling the collar stress through one edge. The two possible
directions change both components of the frame simultaneously. -/
namespace Klein.Stability
open MeasureTheory Real Finset Filter Topology Column Tiles Tiles.Atlas
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Glass
open Gallery

def turn (e : Bool) : ℝ := if e then -1 else 1

structure Segment {g : ℝ} (a : Collar g) (f : ℕ → Solution a) (D : Readout)
    (b : ℕ) (l r : ℝ) where
  rev : Bool
  pos : ℝ → ℝ
  left : pos (-1) = if rev then r else l
  right : pos 1 = if rev then l else r
  diff : ∀ y ∈ Set.Icc (-1:ℝ) 1, HasDerivAt pos (turn rev * jac b y) y
  x : ∀ i < 8, ∀ y ∈ Set.Icc (-1:ℝ) 1, (f i).x (pos y) 0 =
    ((turn rev * gauge b y : ℝ):ℂ) * D b false i y
  y : ∀ i < 8, ∀ y ∈ Set.Icc (-1:ℝ) 1, (f i).y (pos y) 0 =
    ((turn rev * gauge b y : ℝ):ℂ) * D b true i y

namespace Segment
variable {g : ℝ} {a : Collar g} {f : ℕ → Solution a} {D : Readout} {b : ℕ} {l r : ℝ}
    (s : Segment a f D b l r)
theorem point (hb : b ∈ range 36) (i j : ℕ) (hi : i < 8) (hj : j < 8)
    (y : ℝ) (hy : y ∈ Set.Icc (-1:ℝ) 1) :
    jac b y • ((f i).flow (f j).dual).P (s.pos y) 0 = sideValue D i j b y / 2 := by
  change jac b y • ((f i).x (s.pos y) 0 * conj ((f j).y (s.pos y) 0) +
    (f i).y (s.pos y) 0 * conj ((f j).x (s.pos y) 0)) = _
  rw [s.x i hi y hy,s.y i hi y hy,s.x j hj y hy,s.y j hj y hy,map_mul,map_mul,
    Complex.conj_ofReal,Complex.real_smul,Complex.ofReal_mul,sideValue]
  have h := physical b hb y (abs_le.mpr hy)
  cases e : s.rev <;> simp only [turn,e,if_true,Bool.false_eq_true,if_false,
    Complex.ofReal_neg,Complex.ofReal_one] <;>
    linear_combination (D b false i y * conj (D b true j y) + D b true i y * conj (D b false j y))*h

theorem regular (i j : ℕ) : Continuous (fun t => ((f i).flow (f j).dual).P t 0) :=
  ((f i).regular (f j).dual).comp (continuous_id.prodMk continuous_const)

include s in
theorem integral (hb : b ∈ range 36) (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    (∫ t in l..r, ((f i).flow (f j).dual).P t 0) = contribution D i j b := by
  have h := intervalIntegral.integral_comp_smul_deriv
    (a:=(-1:ℝ)) (b:=1) (f:=s.pos) (f':=fun t => turn s.rev * jac b t)
    (by rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]; exact s.diff)
    (continuousOn_const.mul (jac_cont b)) (regular (f:=f) i j)
  have z : (∫ y in (-1:ℝ)..1, jac b y • ((f i).flow (f j).dual).P (s.pos y) 0) =
      contribution D i j b := by
    rw [contribution,← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact s.point hb i j hi hj
  rw [s.left,s.right] at h
  simp only [mul_smul, Function.comp_apply] at h
  cases e : s.rev
  · simp only [e,turn,Bool.false_eq_true,if_false,one_smul,z] at h
    exact h.symm
  · simp only [e,turn,if_true,neg_smul,one_smul,intervalIntegral.integral_neg,z] at h
    exact (intervalIntegral.integral_symm _ _).trans (congrArg Neg.neg h.symm |>.trans (neg_neg _))

#print axioms integral
end Segment
end Glass
end
end Klein.Stability

