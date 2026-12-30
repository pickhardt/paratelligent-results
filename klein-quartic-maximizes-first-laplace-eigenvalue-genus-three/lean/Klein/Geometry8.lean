import AngleSeries
import ColumnConstants
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Endpoint arithmetic for the triangle constants. Only nonnegative
inputs enter the product and quotient operations. -/
namespace Klein.Column
open Real
def Span (x a b : ℝ) := a ≤ x ∧ x ≤ b
namespace Span
variable {x y l u a b c d : ℝ}

theorem point (x : ℝ) : Span x x x := ⟨le_rfl, le_rfl⟩

theorem out (h : Span x l u) (h₁ : a ≤ l) (h₂ : u ≤ b) :
    Span x a b := ⟨h₁.trans h.1,h.2.trans h₂⟩

theorem add (h : Span x l u) (k : Span y a b) : Span (x+y) (l+a) (u+b) :=
  ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem neg (h : Span x l u) : Span (-x) (-u) (-l) :=
  ⟨neg_le_neg h.2,neg_le_neg h.1⟩

theorem sub (h : Span x l u) (k : Span y a b) : Span (x-y) (l-b) (u-a) :=
  ⟨sub_le_sub h.1 k.2,sub_le_sub h.2 k.1⟩

theorem mul (h : Span x l u) (k : Span y a b) (hl : 0 ≤ l) (ha : 0 ≤ a) :
    Span (x*y) (l*a) (u*b) :=
  ⟨mul_le_mul h.1 k.1 ha (hl.trans h.1),
   mul_le_mul h.2 k.2 (ha.trans k.1) ((hl.trans h.1).trans h.2)⟩

theorem sq (h : Span x l u) (hl : 0 ≤ l) : Span (x^2) (l^2) (u^2) :=
  ⟨pow_le_pow_left₀ hl h.1 _, pow_le_pow_left₀ (hl.trans h.1) h.2 _⟩

theorem div (h : Span x l u) (k : Span y a b) (hl : 0 ≤ l) (ha : 0 < a) :
    Span (x/y) (l/b) (u/a) :=
  ⟨(div_le_div_iff₀ (ha.trans_le (k.1.trans k.2)) (ha.trans_le k.1)).mpr
      (mul_le_mul h.1 k.2 (ha.le.trans k.1) (hl.trans h.1)),
   (div_le_div_iff₀ (ha.trans_le k.1) ha).mpr
      (mul_le_mul h.2 k.1 ha.le (hl.trans (h.1.trans h.2)))⟩

theorem rt (h : Span x l u) (_hc : 0 ≤ c) (hd : 0 ≤ d) (e : c^2 ≤ l) (f : u ≤ d^2) :
    Span (√x) c d :=
  ⟨Real.le_sqrt_of_sq_le (e.trans h.1), (sqrt_le_left hd).mpr (h.2.trans f)⟩

theorem abs_sub (h : Span x l u) (a : ℝ) (h₁ : a - 1/10^47 ≤ l) (h₂ : u ≤ a + 1/10^47) :
    |x-a| ≤ 1/10^47 := by
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h.1,h.2]
end Span

noncomputable def t₀ : ℝ := π/7

private theorem heptagon : let z := 2*cos t₀
    3/2 ≤ z ∧ z^3 - z^2 - 2*z + 1 = 0 := by
  have ht : 0 ≤ t₀ := by unfold t₀; positivity
  have lt : t₀ ≤ π/6 := by unfold t₀; linarith only [pi_pos]
  have a := cos_le_cos_of_nonneg_of_le_pi ht (show π/6 ≤ π by linarith only [pi_pos]) lt
  rw [cos_pi_div_six] at a
  have ha : (3:ℝ)/2 ≤ 2 * cos t₀ := by
    have : (3:ℝ)/2 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have f : cos (2*(2*t₀)) = -cos (3*t₀) := by
    rw [show 2*(2*t₀) = π-3*t₀ by unfold t₀; ring, cos_pi_sub]
  rw [cos_two_mul,cos_two_mul,cos_three_mul] at f
  let z := 2*cos t₀
  have eq : (z+2)*(z^3-z^2-2*z+1) = 0 := by
    unfold z
    linarith only [f]
  exact ⟨ha,(mul_eq_zero.mp eq).resolve_left (by unfold z; linarith only [ha])⟩

theorem isolate {l u : ℝ} (hl : 1.5 ≤ 2*l) (hu : 1.5 ≤ 2*u)
    (a : (2*l)^3-(2*l)^2-2*(2*l)+1 < 0)
    (b : 0 < (2*u)^3-(2*u)^2-2*(2*u)+1) : Span (cos t₀) l u := by
  obtain ⟨p,e⟩ := heptagon
  let z := 2*cos t₀
  have pos (r : ℝ) (hr : 1.5 ≤ r) : 0 ≤ z^2+z*r+r^2-z-r-2 := by
    have hz : 1.5 ≤ z := by unfold z; linarith only [p]
    nlinarith only [hr,hz,sq_nonneg (r-1.5),sq_nonneg (z-1.5),
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hz)]
  constructor
  · by_contra! h
    have k := mul_nonneg (show 0 ≤ 2*l-z by unfold z; linarith only [h]) (pos _ hl)
    unfold z at k
    linarith only [k,a,e]
  · by_contra! h
    have k := mul_nonneg (show 0 ≤ z-2*u by unfold z; linarith only [h]) (pos _ hu)
    unfold z at k
    linarith only [k,b,e]
end Klein.Column


/-! Isolation of the algebraic constants for the circular side and
the three unit phases at the vertices. -/
namespace Klein.Column
open Real
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def ht := 1 / √(1-4*sin t₀ ^ 2)
def geoRad := √(ht^2-1)
def edgeP := ht - geoRad
def edgeQ := ht*cos t₀ - √((ht*cos t₀)^2-1)
def arg := edgeQ*sin t₀/geoRad
def angle := arcsin arg

theorem ct : Span (cos t₀) (9009688679024191262361023195074450511659191621318571500535624231994324204279399655/10^82) (9009688679024191262361023195074450511659191621318571500535624231994324204279399656/10^82) := by
  apply isolate <;> norm_num

theorem st : Span (sin t₀) (433883739117558120475768332848358754609990727787459876444547303532203251653198/10^78) (433883739117558120475768332848358754609990727787459876444547303532203251653199/10^78) := by
  rw [sin_eq_sqrt_one_sub_cos_sq (by unfold t₀; positivity) (by unfold t₀; linarith only [pi_pos])]
  apply ((Span.point 1).sub (ct.sq (by norm_num))).rt <;> norm_num

theorem heightD : Span (√(1-4*sin t₀ ^ 2)) (496970425395180896221180392445188538017515047404695435924506219618886489521/10^75) (496970425395180896221180392445188538017515047404695435924506219618886489522/10^75) := by
  apply ((Span.point 1).sub ((Span.point 4).mul (st.sq (by norm_num)) (by norm_num) (by norm_num))).rt <;> norm_num

theorem height : Span (ht) (2012192172612324151598795092716468814663661290120899179875124666847722755/10^72) (2012192172612324151598795092716468814663661290120899179875124666847722756/10^72) := by
  apply ((Span.point 1).div heightD (by norm_num) (by norm_num)).out <;> norm_num

theorem geoRadius : Span (geoRad) (1746114927352236260448091348299009782781955678927380558903677127367495/10^69) (1746114927352236260448091348299009782781955678927380558903677127367496/10^69) := by
  apply ((height.sq (by norm_num)).sub (Span.point 1)).rt <;> norm_num

theorem ep : Span (edgeP) (266077245260087891150703744417459031881705611193518620971447539480/10^66) (266077245260087891150703744417459031881705611193518620971447539481/10^66) := by
  apply (height.sub geoRadius).out <;> norm_num

theorem hcos : Span (ht*cos t₀) (1812922503760634823330640590212888010569742602827900735845964474842819/10^69) (1812922503760634823330640590212888010569742602827900735845964474842820/10^69) := by
  apply (height.mul ct (by norm_num) (by norm_num)).out <;> norm_num

theorem radQ : Span (√((ht*cos t₀)^2-1)) (1512179885014256161111896276525950134900075440178138130425984766209/10^66) (1512179885014256161111896276525950134900075440178138130425984766210/10^66) := by
  apply ((hcos.sq (by norm_num)).sub (Span.point 1)).rt <;> norm_num

theorem eqb : Span (edgeQ) (300742618746378662218744313686937875669667162649762605419979708/10^63) (300742618746378662218744313686937875669667162649762605419979709/10^63) := by
  apply (hcos.sub radQ).out <;> norm_num

theorem argb : Span (arg) (74730093586424254290939745734766653373548755167316943945976/10^60) (74730093586424254290939745734766653373548755167316943945977/10^60) := by
  apply ((eqb.mul st (by norm_num) (by norm_num)).div geoRadius (by norm_num) (by norm_num)).out <;> norm_num

theorem argRange : 0 ≤ arg ∧ arg ≤ 1 := by
  constructor <;> linarith only [argb.1,argb.2]

theorem cosU : Span (cos angle) (997203797181180148225029870878119265655859705362368805274/10^57) (997203797181180148225029870878119265655859705362368805275/10^57) := by
  rw [angle,cos_arcsin]
  apply ((Span.point 1).sub (argb.sq (by norm_num))).rt <;> norm_num

theorem angleRange : 0 ≤ angle ∧ angle ≤ π/2 :=
  ⟨arcsin_nonneg.mpr argRange.1,(arcsin_mem_Icc arg).2⟩

theorem halfRe : Span (cos (-(angle/2))) (99930070478839855269978007417672735570266786372485823/10^53) (99930070478839855269978007417672735570266786372485824/10^53) := by
  rw [cos_neg,cos_half (by linarith only [pi_pos,angleRange.1]) (by linarith only [pi_pos,angleRange.2])]
  apply (((Span.point 1).add cosU).div (Span.point 2) (by norm_num) (by norm_num)).rt <;> norm_num

theorem halfIm : Span (sin (angle/2)) (3739119427632562109582828094423927302680306099141598/10^53) (3739119427632562109582828094423927302680306099141599/10^53) := by
  rw [sin_half_eq_sqrt angleRange.1 (by linarith only [pi_pos,angleRange.2])]
  apply (((Span.point 1).sub cosU).div (Span.point 2) (by norm_num) (by norm_num)).rt <;> norm_num

theorem twiceRe : Span (cos (-(2*t₀))) (6234898018587335305250048840042398106322747308964021053/10^55) (6234898018587335305250048840042398106322747308964021054/10^55) := by
  rw [cos_neg,cos_two_mul]
  apply (((Span.point 2).mul (ct.sq (by norm_num)) (by norm_num) (by norm_num)).sub (Span.point 1)).out <;> norm_num

theorem twiceIm : Span (sin (2*t₀)) (7818314824680298087084445266740577502323345187086875289/10^55) (7818314824680298087084445266740577502323345187086875290/10^55) := by
  rw [sin_two_mul]
  apply (((Span.point 2).mul st (by norm_num) (by norm_num)).mul ct (by norm_num) (by norm_num)).out <;> norm_num

theorem sqrt2 : Span (√2) (1414213562373095048801688724209698078569671875376948073/10^54) (1414213562373095048801688724209698078569671875376948074/10^54) := by
  apply (Span.point 2).rt <;> norm_num

theorem sqrt3 : Span (√3) (1732050807568877293527446341505872366942805253810380628/10^54) (1732050807568877293527446341505872366942805253810380629/10^54) := by
  apply (Span.point 3).rt <;> norm_num

theorem thirdIm : Span (sin (2*π/3)) (866025403784438646763723170752936183471402626905190/10^51) (866025403784438646763723170752936183471402626905191/10^51) := by
  rw [show 2*π/3 = π-π/3 by ring,sin_pi_sub,sin_pi_div_three]
  apply (sqrt3.div (Span.point 2) (by norm_num) (by norm_num)).out <;> norm_num

theorem invRoot : Span (1/(7*√2)) (101015254455221074914406337443549862754976562526924/10^51) (101015254455221074914406337443549862754976562526925/10^51) := by
  apply ((Span.point 1).div ((Span.point 7).mul sqrt2 (by norm_num) (by norm_num)) (by norm_num) (by norm_num)).out <;> norm_num

end
end Klein.Column



/-! The constants required by the three edge checks are enclosed jointly.
The entries are indexed in the order used by the executable program. -/
namespace Klein.Column
open Real
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

private theorem low :
    (74730093586424254290939745734766653373548755167285939907053:ℝ)/10^60 ≤ sin (747998250854712675824438900780834020046945095089/10^49) ∧
    sin (747998250854712675824438900780834020046945095089/10^49) ≤ (74730093586424254290939745734766653373548755167285939907060:ℝ)/10^60 := by
  have h := sine_limits 747998250854712675824438900780834020046945095089 (10^49) 74730093586424254290939745734766653373548755167285939907053 74730093586424254290939745734766653373548755167285939907060
    (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem high :
    (74730093586424254290939745734766653373548755167385660286771:ℝ)/10^60 ≤ sin (747998250854712675824438900780834020046945095090/10^49) ∧
    sin (747998250854712675824438900780834020046945095090/10^49) ≤ (74730093586424254290939745734766653373548755167385660286778:ℝ)/10^60 := by
  have h := sine_limits 747998250854712675824438900780834020046945095090 (10^49) 74730093586424254290939745734766653373548755167385660286771 74730093586424254290939745734766653373548755167385660286778
    (by decide) (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem edgeAngle : Span angle (747998250854712675824438900780834020046945095089/10^49) (747998250854712675824438900780834020046945095090/10^49) := by
  have e : sin angle = arg := sin_arcsin (by linarith only [argRange.1]) argRange.2
  constructor
  · by_contra! h
    have b := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [angleRange.1,pi_pos])
      (by linarith only [pi_gt_three]) h
    linarith only [b,e,low.2,argb.1]
  · by_contra! h
    have b := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [pi_pos]) angleRange.2 h
    linarith only [b,e,high.1,argb.2]

def geoPhase (x : ℝ) := Complex.exp (x * Complex.I)
def parameters : ℕ → ℂ
  | 0 => ht
  | 1 => geoRad
  | 2 => edgeP
  | 3 => edgeQ
  | 4 => angle
  | 5 => geoPhase (2*π/3)
  | 6 => geoPhase (-(2*t₀))
  | 7 => geoPhase (-(angle/2))
  | 8 => geoPhase t₀
  | 9 => ((1/(7*√2):ℝ) : ℂ)
  | 10 => Complex.I
  | _ => 0

private theorem pair {z : ℂ} {a b : ℝ} (h : |z.re - a| ≤ 1/10^47)
    (k : |z.im - b| ≤ 1/10^47) :
    ‖z - Complex.mk a b‖ ≤ 1/10^46 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add h k).trans (by norm_num)

private theorem thirdRe : Span (cos (2*π/3)) (-(1/2)) (-(1/2)) := by
  rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three]
  exact Span.point _

theorem parameters_ok (n : ℕ) :
    ‖parameters n - Complex.mk ((constant n).1 / (10^48:ℝ)) ((constant n).2 / (10^48:ℝ))‖ ≤
      1/(10^46:ℝ) := by
  match n with
  | 0 =>
    apply pair
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply height.abs_sub <;> norm_num
    · norm_num [parameters,constant]
  | 1 =>
    apply pair
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply geoRadius.abs_sub <;> norm_num
    · norm_num [parameters,constant]
  | 2 =>
    apply pair
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply ep.abs_sub <;> norm_num
    · norm_num [parameters,constant]
  | 3 =>
    apply pair
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply eqb.abs_sub <;> norm_num
    · norm_num [parameters,constant]
  | 4 =>
    apply pair
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply edgeAngle.abs_sub <;> norm_num
    · norm_num [parameters,constant]
  | 5 =>
    apply pair
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply thirdRe.abs_sub <;> norm_num
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply thirdIm.abs_sub <;> norm_num
  | 6 =>
    apply pair
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply twiceRe.abs_sub <;> norm_num
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply twiceIm.neg.abs_sub <;> norm_num
  | 7 =>
    apply pair
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply halfRe.abs_sub <;> norm_num
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply halfIm.neg.abs_sub <;> norm_num
  | 8 =>
    apply pair
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply ct.abs_sub <;> norm_num
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply st.abs_sub <;> norm_num
  | 9 =>
    apply pair
    · simp only [parameters,constant,geoPhase,Complex.ofReal_re,Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im,sin_neg]
      apply invRoot.abs_sub <;> norm_num
    · norm_num [parameters,constant]
  | 10 =>
    apply pair
    · norm_num [parameters,constant]
    · norm_num [parameters,constant]
  | k+11 =>
    have a : parameters (k+11) = 0 := by unfold parameters; split <;> first | rfl | omega
    have b : constant (k+11) = (0,0) := by unfold constant; split <;> first | rfl | omega
    apply pair <;> norm_num [a,b]

#print axioms parameters_ok
end
end Klein.Column
