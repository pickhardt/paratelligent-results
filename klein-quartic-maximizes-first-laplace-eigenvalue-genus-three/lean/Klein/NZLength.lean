import NTMarked
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! The total mirror length from the arclength parametrizations. Bound the
three side integrals using a secant in the square of the affine parameter.
Only one oriented bank of each geometric side is counted. -/
namespace Klein.Stability.Glass.Mirrors
open MeasureTheory Real Finset Klein.Column Klein.Stability.Tiles
open Klein.Stability.Tiles.Atlas Klein.Stability.Gallery
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000
variable {g : ℝ} {D : Readout} (m : Mirrors g D)

def arcLength (s : Wall) := ∫ y in (-1:ℝ)..1, Tiles.Atlas.density s y

theorem segment_length {a : Collar g} {f : ℕ → Solution a} {b : ℕ} {l r : ℝ}
    (s : Segment a f D b l r) : r - l = arcLength (wallAt b) := by
  have hi : IntervalIntegrable (jac b) volume (-1) 1 :=
    (jac_cont b).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=s.pos) (a:=(-1:ℝ)) (b:=1) (f':=fun y => turn s.rev * jac b y)
    (by rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]; exact s.diff)
    (hi.const_mul _)
  rw [s.left,s.right,intervalIntegral.integral_const_mul] at h
  change r - l = ∫ y in (-1:ℝ)..1, jac b y
  cases e : s.rev <;> simp only [e,turn,if_true,Bool.false_eq_true,if_false] at h <;> linarith

theorem component_length (k : Fin m.count) :
    (m.collar k).L = ∑ b ∈ m.pieces k, arcLength (wallAt b) := by
  let r := m.route k
  rw [pieces,sum_image r.nodup]
  have sub := Finset.sum_range_sub r.t r.count
  rw [r.last,r.first,sub_zero] at sub
  exact sub.symm.trans (sum_congr rfl fun n hn =>
    segment_length (r.pieces n (mem_range.mp hn)))

theorem total_length : (∑ k, (m.collar k).L) = ∑ b ∈ bank, arcLength (wallAt b) := by
  simp_rw [m.component_length]
  exact_mod_cast (m.split (fun b => (arcLength (wallAt b):ℂ)))

private def t (y : ℝ) := (1+y)/2

private theorem center (y : ℝ) : Slice.center y = (t y:ℂ) := by
  simp only [Slice.center,t,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_ofNat]

private theorem straight (r θ y : ℝ) :
    ‖((r:ℂ)*geoPhase θ)*Slice.center y‖^2 = r^2 * t y ^ 2 := by
  rw [center,norm_mul,norm_mul,norm_geoPhase,mul_one,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs,sq_abs]

private theorem arc (y : ℝ) :
    ‖pt 2 y‖^2 = edgeP^2 + 2*ht*geoRad*(1 - cos (Column.angle*t y)) := by
  change ‖(ht:ℂ) - geoRad * Slice.spiral (-(Complex.I * Column.angle)) y‖^2 = _
  rw [Slice.spiral,center,show -(Complex.I * (Column.angle:ℂ)) * (t y:ℂ) =
      ((-(Column.angle*t y):ℝ):ℂ) * Complex.I by push_cast; ring]
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.exp_re,Complex.exp_im,
    mul_zero,zero_mul,one_mul,mul_one,sub_zero,zero_add,add_zero,exp_zero,cos_neg,sin_neg,
    edgeP]
  linear_combination geoRad^2 * sin_sq_add_cos_sq (Column.angle*t y)

private theorem bent_radius (y : ℝ) :
    ‖pt 2 y‖^2 ≤ 0.0708 + 0.01966 * (t y)^2 := by
  have hp : edgeP ^ 2 ≤ 0.0708 :=
    (pow_le_pow_left₀ (by linarith only [ep.1]) (by linarith only [ep.2] : edgeP ≤ 0.26608)
      2).trans (by norm_num)
  have hm : 0 ≤ ht := by linarith only [Column.height.1]
  have hr : 0 ≤ geoRad := by linarith only [geoRadius.1]
  have ha : 0 ≤ Column.angle := by linarith only [edgeAngle.1]
  have h := mul_le_mul (by linarith only [Column.height.2] : ht ≤ 2.0122)
    (by linarith only [geoRadius.2] : geoRad ≤ 1.74612) hr (by norm_num)
  have j : ht*geoRad*Column.angle^2 ≤ 0.01966 :=
    (mul_le_mul h (pow_le_pow_left₀ ha
      (by linarith only [edgeAngle.2] : Column.angle ≤ 0.0748) 2)
       (sq_nonneg _) (by norm_num)).trans (by norm_num)
  have c : 1 - cos (Column.angle*t y) ≤ (Column.angle*t y)^2/2 := by
    linarith only [one_sub_sq_div_two_le_cos (x:=Column.angle*t y)]
  rw [arc]
  exact add_le_add hp ((mul_le_mul_of_nonneg_left c
    (by positivity : 0 ≤ 2*ht*geoRad)).trans
    (by linarith only [mul_le_mul_of_nonneg_right j (sq_nonneg (t y))]))

private theorem secant (s : Wall) (u A B c d : ℝ)
    (v : ‖Slice.speed s‖ ≤ u)
    (w : ∀ y, ‖pt s y‖^2 ≤ A + B * (t y)^2)
    (hb : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₀ : u ≤ c*(1-A)) (h₁ : u ≤ (c+d)*(1-A-B)) :
    arcLength s ≤ 2 * (c + d/3) := by
  unfold arcLength
  by_cases hi : IntervalIntegrable (Tiles.Atlas.density s) volume (-1) 1
  case neg => rw [intervalIntegral.integral_undef hi]; positivity
  have ci : IntervalIntegrable (fun y => c+d*(t y)^2) volume (-1) 1 :=
    Continuous.intervalIntegrable (by unfold t; fun_prop) _ _
  have prime (y : ℝ) :
      HasDerivAt (fun x => c*x + d*((1+x)^3/12)) (c+d*(t y)^2) y := by
    convert ((hasDerivAt_id' y).const_mul c).add
      (((((hasDerivAt_id' y).const_add 1).pow 3).div_const 12).const_mul d) using 1
    unfold t
    ring
  have mass := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => prime y) ci
  refine (intervalIntegral.integral_mono_on (by norm_num) hi ci ?_).trans
    (mass.trans_le (by norm_num; linarith))
  intro y hy
  have ht : (t y)^2 ≤ 1 := by
    unfold t
    nlinarith only [hy.1,hy.2]
  have low := (conformal s y (abs_le.mpr hy)).1
  rw [Tiles.Atlas.density,div_le_iff₀ (by linarith : 0 < 2*factor (pt s y)),factor]
  refine v.trans (le_trans (b:=(c+d*(t y)^2)*(1-A-B*(t y)^2)) ?_ ?_)
  · have q := mul_nonneg (sq_nonneg (t y)) (sub_nonneg.mpr ht)
    have u₀ := mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht)
    have u₁ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg (t y))
    linarith only [u₀,u₁,mul_nonneg (mul_nonneg hb hd) q]
  · exact mul_le_mul_of_nonneg_left (by linarith only [w y]) (by positivity)

theorem first_side : arcLength 0 ≤ 2 * (0.30075 + 0.02992/3) := by
  have q : 0 ≤ edgeQ := by linarith only [eqb.1]
  have b : edgeQ ≤ 0.30075 := by linarith only [eqb.2]
  refine secant _ 0.30075 0 0.09046 _ _ ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  · change ‖(edgeQ:ℂ)‖ ≤ _
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg q]
  · intro y
    rw [zero_add]
    exact (straight edgeQ t₀ y).trans_le (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ q b 2).trans (by norm_num)) (sq_nonneg _))

theorem second_side : arcLength 1 ≤ 2 * (0.26608 + 0.02028/3) := by
  have p : 0 ≤ edgeP := by linarith only [ep.1]
  have b : edgeP ≤ 0.26608 := by linarith only [ep.2]
  refine secant _ 0.26608 0 0.0708 _ _ ?_ ?_ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  · change ‖(edgeP:ℂ)‖ ≤ _
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  · intro y
    rw [zero_add]
    exact (straight edgeP 0 y).trans_le (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ p b 2).trans (by norm_num)) (sq_nonneg _))

theorem third_side : arcLength 2 ≤ 2 * (0.14058 + 0.00305/3) := by
  refine secant _ 0.13062 0.0708 0.01966 _ _ ?_ bent_radius (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change ‖(geoRad:ℂ)*Column.angle‖ ≤ _
  have r : 0 ≤ geoRad := by linarith only [geoRadius.1]
  have u : 0 ≤ Column.angle := by linarith only [edgeAngle.1]
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg r,abs_of_nonneg u]
  exact (mul_le_mul (by linarith only [geoRadius.2] : geoRad ≤ 1.74612)
    (by linarith only [edgeAngle.2] : Column.angle ≤ 0.0748) u (by norm_num)).trans (by norm_num)

private theorem six_each : ∀ s : Wall, (bank.filter (fun b => wallAt b = s)).card = 6 :=
  by decide +kernel

theorem length_bound : (∑ k, (m.collar k).L) ≤ 8.72 := by
  have count (s : Wall) :
      (∑ b ∈ bank.filter (fun b => wallAt b = s), arcLength (wallAt b)) = 6 * arcLength s := by
    refine (sum_congr rfl (g:=fun _ => arcLength s)
      (fun _ hb => congrArg arcLength (mem_filter.mp hb).2)).trans ?_
    rw [sum_const,six_each,nsmul_eq_mul]
    norm_num
  rw [m.total_length,← sum_fiberwise_of_maps_to
    (fun b (_ : b ∈ bank) => mem_univ (wallAt b))]
  simp_rw [count]
  rw [Fin.sum_univ_three]
  linarith only [first_side,second_side,third_side]

#print axioms length_bound
end
end Klein.Stability.Glass.Mirrors
