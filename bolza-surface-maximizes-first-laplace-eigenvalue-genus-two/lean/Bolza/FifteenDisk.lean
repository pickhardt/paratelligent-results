import FifteenLift

/-! # A pointwise density bound from two radial tests

The disk and annulus enter only through their weighted integrals.
Expanding a centered square allows the same estimate to work for
both signs of the covariance. The rational scales 0.344 and −0.15
avoid rounding any square roots.
-/
namespace Bolza.Crossing
open MeasureTheory
noncomputable section
set_option maxHeartbeats 2800000

namespace DiskTests
def r : ℝ := 0.22
def s : ℝ := 0.3547
def c : ℝ := (r^2/2-2*r^3/3+r^4/4)/(r^3/3-r^4/2+r^5/5)
def I : ℝ := r-c*r^2/2
def J : ℝ := r-r^2+r^3/3-c*(r^2/2-2*r^3/3+r^4/4)
def D : ℝ := s/(1-s)-1/9
end DiskTests

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
open DiskTests in
/-- Local radial data at a center. Here b is the squared first
Taylor coefficient of the one-form vanishing at the center. -/
structure DiskTests (P : JetPair ν) (x : Ω) where
  w : Ω → ℝ
  ann : Ω → ℝ
  b : ℝ
  intW : Integrable w ν
  intW2 : Integrable (fun y => w y ^ 2) ν
  intWU : Integrable (fun y => w y * P.U y) ν
  intA : Integrable ann ν
  intA2 : Integrable (fun y => ann y ^ 2) ν
  intAU : Integrable (fun y => ann y * P.U y) ν
  massW : (∫ y, w y ∂ν) = I
  sqW : (∫ y, w y ^ 2 ∂ν) = J
  massA : (∫ y, ann y ∂ν) = D
  sqA : (∫ y, ann y ^ 2 ∂ν) = D
  disk : (∫ y, w y * P.U y ∂ν) ≤ J * P.U x
  annulus : P.U x * (s-0.1) + b * (s^2-0.01)/2 ≤ ∫ y, ann y * P.U y ∂ν
  wronskian : ‖B 1 P.u 0 1 x‖^2 = P.U x * b

namespace DiskTests
variable {P : JetPair ν} {x : Ω} [IsProbabilityMeasure ν]

theorem centered (hm : (∫ y, P.U y ∂ν) = 2) (hv : 6*P.H 0-4 < 0.00554)
    {w : Ω → ℝ} (iw : Integrable w ν) (iw2 : Integrable (fun y => w y ^ 2) ν)
    (iwU : Integrable (fun y => w y * P.U y) ν) {m j : ℝ}
    (hw : (∫ y, w y ∂ν) = m) (hw2 : (∫ y, w y ^ 2 ∂ν) = j) (a : ℝ) :
    0 < 0.00554 + a^2*(j-m^2) + 2*a*((∫ y, w y * P.U y ∂ν) - 2*m) := by
  have iu : Integrable P.U ν := Integrable.of_integral_ne_zero (by rw [hm]; norm_num)
  have i := P.integrable_sq.add (iw2.const_mul (a^2))
  have j' := i.add (iwU.const_mul (2*a))
  have k := (iu.const_mul (4+2*a*m)).add (iw.const_mul (4*a+2*a^2*m))
  have le := integral_mono (k.sub (integrable_const ((2+a*m)^2))) j' (by
    intro y
    simp only [Pi.sub_apply, Pi.add_apply]
    linarith only [sq_nonneg (P.U y - 2 + a*(w y - m))])
  rw [integral_sub' k (integrable_const _), integral_add' (iu.const_mul _)
      (iw.const_mul _), integral_add' i (iwU.const_mul _),
      integral_add' P.integrable_sq (iw2.const_mul _), integral_const,
      measureReal_univ_eq_one, one_smul] at le
  simp only [integral_const_mul, hw, hw2, hm, ← P.H_zero] at le
  linarith only [le,hv]

theorem sharp (t : DiskTests P x) (hm : (∫ y, P.U y ∂ν) = 2)
    (hv : 6*P.H 0-4 < 0.00554) :
    1.60746 < P.U x ∧ t.b < 8.71455 ∧ P.rho x < 2.71066 := by
  have h := centered hm hv t.intW t.intW2 t.intWU t.massW t.sqW 0.344
  have e := t.disk
  norm_num [I, J, c, r] at h e
  have hu : 1.60746 < P.U x := by linarith only [h,e]
  have k := centered hm hv t.intA t.intA2 t.intAU t.massA t.sqA (-0.15)
  have f := t.annulus
  norm_num [D,s] at k f
  have hb : t.b < 8.71455 := by linarith only [hu,k,f]
  refine ⟨hu,hb,?_⟩
  have hp : 0 < P.U x := by linarith only [hu]
  rw [JetPair.rho, t.wronskian, div_lt_iff₀ (by positivity)]
  have l : t.b < 2.71066 * (2*P.U x) := by linarith only [hu,hb]
  linarith only [mul_lt_mul_of_pos_left l hp]

theorem bound (t : DiskTests P x) (hm : (∫ y, P.U y ∂ν) = 2)
    (hv : 6*P.H 0-4 < 0.00554) : 1.6 < P.U x ∧ P.rho x ≤ 2.74 := by
  obtain ⟨hu,_,hρ⟩ := t.sharp hm hv
  exact ⟨lt_trans (by norm_num) hu, le_trans hρ.le (by norm_num)⟩

#print axioms bound
end DiskTests
end
end Bolza.Crossing
