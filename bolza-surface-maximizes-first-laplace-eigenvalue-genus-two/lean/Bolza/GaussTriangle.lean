import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Sqrt

/-! The triangular disk chart. The origin has a whole edge of preimages.
Removing that edge gives an injective chart on a full-measure subset. -/
namespace Bolza.Triangle
noncomputable section
open MeasureTheory Set
set_option maxHeartbeats 4000000

abbrev Plane := ℝ × ℝ
def rect : Set Plane := Ioc 0 1 ×ˢ Icc 0 1
def chart (p q : ℝ) (x : Plane) : Plane :=
  let t := q*x.2
  let d := (1+p^2*t^2)⁻¹
  (x.1 * (p*(1+t^2)) * d,x.1 * (t*(1-p^2)) * d)
def jac (p q : ℝ) (x : Plane) : ℝ :=
  x.1*q*p*(1-p^2)*(1-(q*x.2)^2)/(1+p^2*(q*x.2)^2)^2

private theorem det (L : Plane →L[ℝ] Plane) :
    L.det = (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2 := by
  change LinearMap.det L.toLinearMap = _
  rw [←LinearMap.det_toMatrix (Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem den_pos (p t : ℝ) : 0 < 1+p^2*t^2 := by positivity

theorem derivative (p q : ℝ) (x : Plane) :
    DifferentiableAt ℝ (chart p q) x ∧ (fderiv ℝ (chart p q) x).det = jac p q x := by
  have dr := hasFDerivAt_fst (𝕜:=ℝ) (p:=x)
  have dt := (hasFDerivAt_snd (𝕜:=ℝ) (p:=x)).const_mul q
  have ds := dt.mul dt
  have du := (ds.const_mul (p^2)).const_add 1
  have n : 1+p^2*(q*x.2*(q*x.2)) ≠ 0 := by simpa only [sq] using (den_pos p (q*x.2)).ne'
  have di := (hasFDerivAt_inv n).comp x du
  have d := ((dr.mul ((ds.const_add 1).const_mul p)).mul di).prodMk
    ((dr.mul (dt.mul_const (1-p^2))).mul di)
  unfold chart
  simp only [sq,Function.comp_def] at d ⊢
  refine ⟨d.differentiableAt,?_⟩
  rw [d.fderiv,det]
  simp [jac,smul_eq_mul]
  rw [div_eq_mul_inv,←inv_pow]
  ring

structure Admissible (p q : ℝ) : Prop where
  p0 : 0 < p
  p1 : p < 1
  q0 : 0 < q
  q1 : q < 1

def slope (p t : ℝ) := t*(1-p^2)/(p*(1+t^2))

variable {p q : ℝ}

private theorem direct {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 < 1-p^2 :=
  by nlinarith [hp.1,hp.2]

theorem Admissible.mono (h : Admissible p q) : StrictMonoOn (slope p) (Icc 0 q) := by
  intro t ht u hu l
  have h₁ := h.p0
  have h₂ : 0 < 1-t*u := by nlinarith [mul_le_mul_of_nonneg_right ht.2 hu.1,
    mul_le_mul_of_nonneg_right h.q1.le hu.1,hu.2,h.q1]
  apply (div_lt_div_iff₀ (by positivity : 0 < p*(1+t^2)) (by positivity : 0 < p*(1+u^2))).mpr
  linarith only [mul_pos (mul_pos (mul_pos (sub_pos.mpr l) h₂) h₁) (direct ⟨h.p0,h.p1⟩)]

private theorem ratio {x : Plane} (h : Admissible p q) (hx : 0 < x.1) :
    (chart p q x).2 / (chart p q x).1 = slope p (q*x.2) := by
  have hp := h.p0
  unfold chart slope
  dsimp
  field_simp [den_pos p (q*x.2)]
  ring

private theorem segment (h : Admissible p q) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    q*u ∈ Icc 0 q :=
  ⟨mul_nonneg h.q0.le hu.1,mul_le_of_le_one_right h.q0.le hu.2⟩

theorem Admissible.inj (h : Admissible p q) : InjOn (chart p q) rect := by
  rintro ⟨r,v⟩ ⟨hr,hv⟩ ⟨s,w⟩ ⟨hs,hw⟩ e
  have t := ratio (x:=(r,v)) h hr.1
  rw [e,ratio h hs.1] at t
  have i := h.mono.injOn (segment h hw) (segment h hv) t
  have j : w = v := mul_left_cancel₀ h.q0.ne' i
  subst w
  have hp := h.p0
  have eq := congrArg Prod.fst e
  simp only [chart] at eq
  have k : r = s := mul_right_cancel₀ (by positivity : p*(1+(q*v)^2) ≠ 0)
    (mul_right_cancel₀ (inv_ne_zero (den_pos p (q*v)).ne') eq)
  rw [k]

theorem Admissible.jac_pos (h : Admissible p q) {x : Plane} (hx : x ∈ rect) :
    0 < jac p q x := by
  have pt := segment h hx.2
  have ht : 0 < 1-(q*x.2)^2 := by
    nlinarith [pt.1,pt.2,h.q1]
  exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos hx.1.1 h.q0) h.p0)
    (direct ⟨h.p0,h.p1⟩)) ht) (pow_pos (den_pos _ _) _)

def square : Set Plane := Icc 0 1 ×ˢ Icc 0 1

theorem Admissible.substitution (h : Admissible p q) (G : Plane → ℝ)
    (hg : ContinuousOn G (chart p q '' square)) :
    (∫ z in chart p q '' rect, G z) =
      ∫ r in Icc (0:ℝ) 1, ∫ v in Icc (0:ℝ) 1, jac p q (r,v)*G (chart p q (r,v)) := by
  have m : MeasurableSet rect := measurableSet_Ioc.prod measurableSet_Icc
  have d : ∀ x ∈ rect, HasFDerivWithinAt (chart p q) (fderiv ℝ (chart p q) x) rect x :=
    fun x _ => (derivative p q x).1.hasFDerivAt.hasFDerivWithinAt
  have cp : Continuous (chart p q) := continuous_iff_continuousAt.mpr
    (fun x => (derivative p q x).1.continuousAt)
  have cj : Continuous (jac p q) := by
    unfold jac
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact fun x => (pow_pos (den_pos _ _) _).ne'
  have int : IntegrableOn (fun x => jac p q x*G (chart p q x)) rect volume :=
    ((cj.continuousOn.mul (hg.comp cp.continuousOn (mapsTo_image _ _))).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono_left Ioc_subset_Icc_self)
  letI : (volume : Measure Plane).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    infer_instance
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume m d h.inj]
  calc
    _ = ∫ x in rect, jac p q x*G (chart p q x) := by
      apply setIntegral_congr_fun m
      intro x hx
      dsimp only
      rw [(derivative p q x).2,abs_of_pos (h.jac_pos hx),smul_eq_mul]
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc]
      rw [Measure.volume_eq_prod ℝ ℝ] at int ⊢
      exact setIntegral_prod _ int

def radiusSq (z : Plane) := z.1^2 + z.2^2
def triangle (p q : ℝ) : Set Plane := {z | 0 < z.1 ∧ 0 ≤ z.2 ∧
  z.2 ≤ slope p q*z.1 ∧ radiusSq z < 1 ∧ (1+p^2)*z.1 ≤ p*(1+radiusSq z)}

private theorem radial (p q r v : ℝ) : radiusSq (chart p q (r,v)) =
    r^2 * ((p^2 + (q*v)^2)/(1+p^2*(q*v)^2)) := by
  simp [radiusSq,chart]
  field_simp [den_pos p (q*v)]
  ring

private theorem edge (p q r v : ℝ) : p*(1+radiusSq (chart p q (r,v))) -
    (1+p^2)*(chart p q (r,v)).1 =
    p*(1-r)*(1-r*((p^2 + (q*v)^2)/(1+p^2*(q*v)^2))) := by
  rw [radial]
  simp only [chart]
  field_simp [den_pos p (q*v)]
  ring

private theorem arc (h : Admissible p q) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (p^2 + (q*v)^2)/(1+p^2*(q*v)^2) ∈ Ico (0:ℝ) 1 := by
  have pt := segment h hv
  have ht : 0 < 1-(q*v)^2 := by nlinarith [pt.1,pt.2,h.q1]
  refine ⟨by positivity,(div_lt_one (den_pos _ _)).mpr ?_⟩
  linarith only [mul_pos ht (direct ⟨h.p0,h.p1⟩)]

theorem Admissible.image (h : Admissible p q) : chart p q '' rect = triangle p q := by
  have hp := h.p0
  have hq := h.q0
  ext z
  constructor
  · rintro ⟨⟨r,v⟩,⟨hr,hv⟩,rfl⟩
    have ht := segment h hv
    have ar := arc h hv
    have r0 : 0 < r := hr.1
    have r1 : r ≤ 1 := hr.2
    have x : 0 < (chart p q (r,v)).1 := by simp only [chart]; positivity
    have m := ratio (x:=(r,v)) h r0
    refine ⟨x,?_,?_,?_,?_⟩
    · exact mul_nonneg (mul_nonneg r0.le (mul_nonneg ht.1 (direct ⟨h.p0,h.p1⟩).le))
        (inv_nonneg.mpr (den_pos _ _).le)
    · apply (div_le_iff₀ x).mp
      rw [m]
      exact h.mono.monotoneOn ht ⟨hq.le,le_rfl⟩ ht.2
    · rw [radial]
      exact lt_of_le_of_lt (mul_le_of_le_one_left ar.1 (by nlinarith)) ar.2
    · apply sub_nonneg.mp
      rw [edge]
      exact mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr r1))
        (sub_nonneg.mpr ((mul_le_of_le_one_left ar.1 r1).trans ar.2.le))
  · rintro ⟨zx,zy,za,zb,zc⟩
    have c : Continuous (slope p) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)
    have m : z.2/z.1 ∈ Icc (slope p 0) (slope p q) :=
      ⟨by simpa [slope] using div_nonneg zy zx.le,(div_le_iff₀ zx).mpr za⟩
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc hq.le c.continuousOn m
    let v := t / q
    have hv : v ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 hq.le,(div_le_one hq).mpr ht.2⟩
    have ev : q*v = t := mul_div_cancel₀ t hq.ne'
    let r := z.1 / ((p*(1+t^2))*(1+p^2*t^2)⁻¹)
    have r0 : 0 < r := div_pos zx (by positivity)
    have fst : (chart p q (r,v)).1 = z.1 := by
      simp only [chart,ev]
      rw [mul_assoc r]
      exact div_mul_cancel₀ z.1 (by positivity : (p*(1+t^2))*(1+p^2*t^2)⁻¹ ≠ 0)
    have eq : chart p q (r,v) = z := by
      have a := ratio (x:=(r,v)) h r0
      simp only [fst,ev,e] at a
      exact Prod.ext fst ((div_left_inj' zx.ne').mp a)
    refine ⟨(r,v),⟨⟨r0,?_⟩,hv⟩,eq⟩
    rw [←eq,radial] at zb
    rw [←eq] at zc
    have s := sub_nonneg.mpr zc
    rw [edge] at s
    have a := arc h hv
    have aux : ∀ R S : ℝ, 0 ≤ S → S < 1 → R^2*S < 1 → 0 < 1-R*S := by
      intro R S sn sl rl
      nlinarith [mul_le_mul_of_nonneg_left sl.le (mul_nonneg (sq_nonneg R) sn),
        sq_nonneg (R*S-1)]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (nonneg_of_mul_nonneg_left s (aux _ _ a.1 a.2 zb)) hp)

#print axioms Admissible.image
#print axioms Admissible.substitution
end
end Bolza.Triangle
