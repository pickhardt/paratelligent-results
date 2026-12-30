import EighteenCorrectionSym
import EighteenMetric
import EighteenTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The mass and energy of an explicit two-mode correction

Both scalar fields (real values embedded in ℂ) and gradients in orthonormal
frames use the same real Gram formula. The three rows are the diagonal
coupling tensor contracted with the normalized odd deformation. -/
namespace Bolza.Correct
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

variable {X : Type} [MeasurableSpace X]

structure Ortho (ν : Measure X) (D : ℝ) where
  u : X → ℂ
  v : X → ℂ
  iu : Integrable (fun x => ‖u x‖^2) ν
  iv : Integrable (fun x => ‖v x‖^2) ν
  ix : Integrable (fun x => (u x * conj (v x)).re) ν
  first : ∫ x, ‖u x‖^2 ∂ν = D
  second : ∫ x, ‖v x‖^2 ∂ν = D
  orth : ∫ x, (u x * conj (v x)).re ∂ν = 0

namespace Ortho
variable {ν : Measure X} {D : ℝ} (f : Ortho ν D)

def mode (a b : ℝ) (x : X) : ℂ := (-gamma:ℝ) * ((a:ℂ)*f.u x + (b:ℂ)*f.v x)

theorem norm (a b : ℝ) :
    ∫ x, ‖f.mode a b x‖^2 ∂ν = gamma^2*(a^2+b^2)*D := by
  have point (x : X) :
      ‖f.mode a b x‖^2 = gamma^2 *
        (a^2 * ‖f.u x‖^2 + b^2 * ‖f.v x‖^2 + (2*a*b) * (f.u x * conj (f.v x)).re) := by
    unfold mode
    rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,neg_sq,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_add,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,norm_mul,norm_mul,mul_pow,mul_pow,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
      map_mul,Complex.conj_ofReal,
      show (a:ℂ)*f.u x*((b:ℂ)*conj (f.v x)) = ((a*b:ℝ):ℂ)*(f.u x * conj (f.v x)) by
        push_cast; ring,Complex.re_ofReal_mul]
    ring
  simp_rw [point]
  rw [integral_const_mul,integral_add ((f.iu.const_mul (a^2)).add'' (f.iv.const_mul (b^2)))
      (f.ix.const_mul (2*a*b)),integral_add (f.iu.const_mul (a^2)) (f.iv.const_mul (b^2)),
      integral_const_mul,integral_const_mul,integral_const_mul,f.first,f.second,f.orth]
  ring

def average (i j k : ℝ) :=
  ((∫ x, ‖f.mode ((-Real.sqrt 3/2)*i) (-i/2) x‖^2 ∂ν) +
   (∫ x, ‖f.mode ((-Real.sqrt 3/2)*j) (j/2) x‖^2 ∂ν) +
   (∫ x, ‖f.mode 0 k x‖^2 ∂ν))/3

theorem triple (i j k : ℝ) :
    3*f.average i j k = gamma^2*tensorNorm i j k*D := by
  unfold average tensorNorm
  rw [f.norm,f.norm,f.norm]
  ring

end Ortho

structure Pair (w B p lam A : ℝ) where
  X : Type
  [meas : MeasurableSpace X]
  ν : Measure X
  values : Ortho ν 1
  gradients : Ortho ν (lam+3*A)
  i : ℝ
  j : ℝ
  k : ℝ
  coordinates : w^2 = i^2+j^2+k^2
  mass : B = values.average i j k
  dirichlet : p = gradients.average i j k

def Pair.correction {w B p lam A : ℝ} (q : Pair w B p lam A) :
    Correction w B p lam A := by
  letI := q.meas
  have m : 3*B = gamma^2*tensorNorm q.i q.j q.k := by
    linarith only [q.mass,q.values.triple q.i q.j q.k]
  have d : p = (lam+3*A)*B := by
    rw [q.dirichlet]
    linarith only [q.gradients.triple q.i q.j q.k,congrArg (fun x : ℝ => (lam+3*A)*x) m]
  have n : 0 ≤ lam+3*A := by
    rw [← q.gradients.first]
    exact integral_nonneg fun x => sq_nonneg _
  refine ⟨q.i,q.j,q.k,q.coordinates,m,d,?_⟩
  rw [d]
  apply mul_nonneg n
  rw [tensorNorm_eq, ← q.coordinates] at m
  linarith only [m,mul_nonneg (sq_nonneg gamma) (sq_nonneg w)]

#print axioms Pair.correction
end
end Bolza.Correct

theorem Bolza.Correction.energy_bound {w B p lam A : ℝ} (c : Bolza.Correction w B p lam A)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (lu : lam ≤ 3.838889) (a : A ≤ 1.47128) :
    p ≤ 1.46 := by
  have m := c.gram
  rw [Bolza.tensorNorm_eq,← c.coordinates] at m
  have n : 0 ≤ B := by linarith only [m,mul_nonneg (sq_nonneg Bolza.gamma) (sq_nonneg w)]
  unfold Bolza.gamma at m
  linarith only [c.energy,mul_le_mul_of_nonneg_right lu n,
    mul_le_mul_of_nonneg_right a n,m,pow_le_pow_left₀ hw hw' 2]

#print axioms Bolza.Correction.energy_bound


/-! # The corrected energy from pointwise Beltrami gradients

Integration uses the same surface for each of the three tests. Changes of
orthonormal frame are represented by the unit complex number r. The sign of r
absorbs the odd parity of the base function, so its correction has sign minus.
Only second-order moments of the unperturbed data enter the estimates. -/
namespace Bolza.Correct
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
set_option maxHeartbeats 4000000
set_option maxRecDepth 13000

theorem flip (r m f : ℂ) (unit : ‖r‖ = 1) (t : ℝ) :
    energy t (r^2*conj m) (r*conj f) = energy t m f := by
  have q : conj r * r = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,unit]
    norm_num
  have v : conj (r^2*conj m)*(r*conj f)*(r*conj f) = conj (conj m*f*f) := by
    rw [map_mul,map_pow]
    calc
      _ = (conj r * r)^2 * (conj (conj m)*conj f*conj f) := by ring
      _ = _ := by rw [q,one_pow,one_mul,map_mul,map_mul]
  unfold energy V
  rw [norm_mul,norm_pow,norm_mul,unit,one_pow,one_mul,one_mul,
    Complex.norm_conj,Complex.norm_conj,v,Complex.conj_re]

theorem flip_sum (r a b : ℂ) (t : ℝ) :
    r*conj a + t*(-(r*conj b)) = r*conj (a+t*(-b)) := by
  rw [map_add,map_mul,Complex.conj_ofReal,map_neg]
  ring

/-- The pointwise Jacobian cancels the conformal scaling. -/
theorem energy_pullback {t u : ℝ} {m a b g h : ℂ}
    (pos : 0 < 1-‖(t:ℂ)*m‖^2)
    (pull : a+t*b = h+((t:ℂ)*m)*conj h) (scale : ‖h‖^2 = Real.exp (2*u)*‖g‖^2) :
    energy t m (a+t*b) = Deformation.jac ((t:ℂ)*m) u * ‖g‖^2 := by
  have e := Deformation.energy_identity pull scale
  have v (k : ℂ) : V (↑t*m) k k = t*V m k k := by
    unfold V
    rw [map_mul,Complex.conj_ofReal,
      show (t:ℂ)*conj m*k*k = (t:ℂ)*(conj m*k*k) by ring,Complex.re_ofReal_mul]
    ring
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at pos
  rw [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,v] at e
  unfold energy
  apply (div_eq_iff pos.ne').mpr
  linarith only [e]

theorem transfer {X : Type} [MeasurableSpace X] {ν δ : Measure X} {t : ℝ}
    (d : Deformation.Metric ν δ t) (ht : 0 < t) (hT : t ≤ 0.04)
    {a b m g : X → ℂ} (base : ∀ x, d.bel x = (t:ℂ)*m x)
    (pull : ∀ x, ∃ h : ℂ, a x+t*b x = h+d.bel x*conj h ∧
      ‖h‖^2 = Real.exp (2*d.u x)*‖g x‖^2)
    (j : Integrable (fun x => ‖g x‖^2) δ) :
    Integrable (fun x => energy t (m x) (a x+t*b x)) ν ∧
    (∫ x, energy t (m x) (a x+t*b x) ∂ν) = 4*Real.pi*(∫ x, ‖g x‖^2 ∂δ) := by
  have h : 0 < Deformation.margin t := by
    unfold Deformation.margin
    linarith only [pow_le_pow_left₀ ht.le hT 2]
  have point : (fun x => energy t (m x) (a x+t*b x)) =
      (fun x => Deformation.jac (d.bel x) (d.u x) * ‖g x‖^2) := by
    funext x
    obtain ⟨k,hk,eq⟩ := pull x
    have pos := h.trans_le (d.factor x)
    rw [base x] at pos hk
    rw [base x]
    exact energy_pullback pos hk eq
  rw [point]
  exact d.transfer ht hT j

#print axioms transfer

theorem integrate {X : Type} [MeasurableSpace X] {ν : Measure X}
    {f g a b w v c : X → ℝ} (t : ℝ)
    (hf : Integrable f ν) (hg : Integrable g ν) (ha : Integrable a ν) (hb : Integrable b ν)
    (hw : Integrable w ν) (hv : Integrable v ν) (hc : Integrable c ν)
    (bound : ∀ x, (f x + g x)/2 ≤ a x + t^2*b x + (t*v x/2 + t^2*c x) + 2*t^2*w x +
      t^4*(27*w x + 8*b x)) :
    ((∫ x, f x ∂ν) + (∫ x, g x ∂ν))/2 ≤
      (∫ x, a x ∂ν) + (t^2+8*t^4)*(∫ x, b x ∂ν) +
      (2*t^2+27*t^4)*(∫ x, w x ∂ν) + (t/2)*(∫ x, v x ∂ν) + t^2*(∫ x, c x ∂ν) := by
  have h := integral_mono ((hf.add'' hg).const_mul (1/2:ℝ))
    ((((ha.add'' (hb.const_mul (t^2+8*t^4))).add'' (hw.const_mul (2*t^2+27*t^4))).add''
      (hv.const_mul (t/2))).add'' (hc.const_mul (t^2))) (by
        intro x
        linarith only [bound x])
  rw [integral_const_mul, integral_add hf hg,
    integral_add (((ha.add'' (hb.const_mul (t^2+8*t^4))).add'' (hw.const_mul (2*t^2+27*t^4))).add''
      (hv.const_mul (t/2))) (hc.const_mul (t^2)),
    integral_add ((ha.add'' (hb.const_mul (t^2+8*t^4))).add'' (hw.const_mul (2*t^2+27*t^4)))
      (hv.const_mul (t/2)),
    integral_add (ha.add'' (hb.const_mul (t^2+8*t^4))) (hw.const_mul (2*t^2+27*t^4)),
    integral_add ha (hb.const_mul (t^2+8*t^4)),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul] at h
  linarith only [h]

end
end Bolza.Correct
