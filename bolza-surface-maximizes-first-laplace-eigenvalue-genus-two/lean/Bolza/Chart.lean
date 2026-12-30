import ChartNorm
import ChartRoot
import ChartJensen

namespace Bolza
noncomputable section
set_option maxHeartbeats 3000000

/-! ## Section 3.3. All coordinates in Box are *absolute values*. -/

structure Box where
  b : ℝ
  c : ℝ
  e : ℝ
  bn : 0 ≤ b
  cn : 0 ≤ c
  en : 0 ≤ e

def Box.within (p : Box) (b c e : ℝ) : Prop := p.b ≤ b ∧ p.c ≤ c ∧ p.e ≤ e

def S (h : ℝ) := 0.714 * 0.104 * h / 40
def Y (h : ℝ) := 0.535 * 7.82 * h^2

/-- Triangle inequalities in the coordinate with a root of modulus one. -/
def Columns (p : Box) (h : ℝ) : Prop :=
  let s := S h
  let t := 2*s
  let y := Y h
  39.6*p.b ≤ y + 42*t + 2016*s*s ∧
  79.2*p.c ≤ 4*y + 50.4*p.b*s + 168*s + 4032*s*t ∧
  (396-168*s)*p.e ≤ 4*y + 15.84*p.b*p.c + 50.4*p.b*s + 67.2*p.c*t +
    168*(1+p.b+p.c)*s + 4032*t*s

theorem firstBox {p : Box} (h : Columns p (6/5)) : p.within 0.157113 0.309723 0.064628 := by
  unfold Columns S Y at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hb : p.b ≤ 0.157113 := by linarith
  have hc : p.c ≤ 0.309723 := by linarith
  have hbc := mul_le_mul hb hc p.cn (by norm_num)
  have he : p.e ≤ 0.064628 := by linarith
  exact ⟨hb,hc,he⟩

theorem secondBox {p : Box} (h : Columns p 0.801) :
    p.within 0.071052 0.139016 0.028420 ∧ 0.7615 < 1-p.b-p.c-p.e := by
  unfold Columns S Y at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hb : p.b ≤ 0.071052 := by linarith
  have hc : p.c ≤ 0.139016 := by linarith
  have hbc := mul_le_mul hb hc p.cn (by norm_num)
  have he : p.e ≤ 0.028420 := by linarith
  exact ⟨⟨hb,hc,he⟩,by linarith⟩

/-- Absolute-value version of x = aX, where |a|^4 = |d|. -/
def Rescaled (p q : Box) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ 1-p.b-p.c-p.e ≤ r^4 ∧
    q.b*r^2 = p.b ∧ q.c*r^3 = p.c ∧ q.e*r^5 = p.e

theorem rescale {p q : Box} (h : Columns p 0.801) (a : Rescaled p q) :
    q.within 0.083 0.172 0.041 := by
  obtain ⟨⟨hb,hc,he⟩,hd⟩ := secondBox h
  obtain ⟨r,hr,h4,rb,rc,re⟩ := a
  have hl : (0.934:ℝ) ≤ r := by
    by_contra! hn
    have hp := pow_le_pow_left₀ hr hn.le 4
    linarith
  have hpow (n : ℕ) := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.934) hl n
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left (hpow 2) q.bn]
  · linarith [mul_le_mul_of_nonneg_left (hpow 3) q.cn]
  · linarith [mul_le_mul_of_nonneg_left (hpow 5) q.en]

/-- The normalized estimates after using the Gram matrix. The last line
uses the difference of the two endpoint coefficients of the fifth bracket. -/
def OperatorBounds (p : Box) : Prop :=
  let s := S (1/1.35)
  let t := 1.414214*s
  let y := Y (1/1.35)
  39.6*p.b ≤ y+42*t+2016*s*s ∧
  79.2*p.c ≤ 2*y+50.4*p.b*s+168*s+4032*s*t ∧
  396*p.e ≤ 2*y + 15.84*p.b*p.c + 50.4*p.b*s + 67.2*p.c*t + 168*s + 4032*t*s ∧
  79.2*p.b ≤ 1.414214*y + 84*t + 4032*s*s + 15.84*p.c^2 + 16.8*p.c*s + 252*p.e*s

theorem tighten {p : Box} (h : OperatorBounds p) :
    p.within 0.045 0.064 0.0135 := by
  unfold OperatorBounds S Y at h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hb : p.b ≤ 0.061 := by linarith
  have hc : p.c ≤ 0.062 := by linarith
  have hbc := mul_le_mul hb hc p.cn (by norm_num)
  have he : p.e ≤ 0.0135 := by linarith
  have hcc := pow_le_pow_left₀ p.cn hc 2
  exact ⟨by linarith, by linarith, he⟩

def Quintic.box (p : Quintic) : Box :=
  ⟨‖p.b‖,‖p.c‖,‖p.e‖,norm_nonneg _,norm_nonneg _,norm_nonneg _⟩

/-- Tensor evaluation estimates with the binomial factors for the
two columns or the square-root factors for the operator norm. -/
structure Evaluation (p : Quintic) (r v h k j : ℝ) : Prop where
  sigma : 40*‖p.σ‖ ≤ r*h
  tau : 40*‖p.τ‖ ≤ k*r*h
  upsilon : 40*‖p.υ‖ ≤ r*h
  top : ‖p.n4‖ ≤ v*h^2
  cubic : ‖p.n3‖ ≤ j*v*h^2
  linear : ‖p.n1‖ ≤ j*v*h^2

variable {p : Quintic} {r v h k j : ℝ}

theorem Evaluation.coeffs (a : Evaluation p r v h k j)
    (hr : r ≤ 0.714*0.104) (hv : v ≤ 0.535*7.82)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hj : 0 ≤ j) :
    ‖p.σ‖ ≤ S h ∧ ‖p.τ‖ ≤ k*S h ∧ ‖p.υ‖ ≤ S h ∧
    ‖p.n4‖ ≤ Y h ∧ ‖p.n3‖ ≤ j*Y h ∧ ‖p.n1‖ ≤ j*Y h := by
  have u := mul_le_mul_of_nonneg_right hr hh
  have w := mul_le_mul_of_nonneg_right hv (sq_nonneg h)
  unfold S Y
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [u,a.sigma]
  · linarith only [mul_le_mul_of_nonneg_left u hk,a.tau]
  · linarith only [u,a.upsilon]
  · exact a.top.trans w
  · linarith only [mul_le_mul_of_nonneg_left w hj,a.cubic]
  · linarith only [mul_le_mul_of_nonneg_left w hj,a.linear]

theorem Evaluation.transfer (a : Evaluation p r v h k j)
    (hr : r ≤ 0.714*0.104) (hv : v ≤ 0.535*7.82)
    (hh : 0 ≤ h) (hk : 0 ≤ k) (hj : 0 ≤ j) :
    let s := S h
    let t := k*s
    let y := Y h
    39.6*‖p.b‖ ≤ y + 42*t + 2016*s*s ∧
    79.2*‖p.c‖ ≤ j*y + 50.4*‖p.b‖*s + 168*s + 4032*s*t ∧
    396*‖p.e‖ ≤ j*y + 15.84*‖p.b‖*‖p.c‖ + 50.4*‖p.b‖*s +
      67.2*‖p.c‖*t + 168*‖p.d‖*s + 4032*t*s := by
  obtain ⟨b,c,e⟩ := p.triangles
  obtain ⟨σ,τ,υ,top,cu,lin⟩ := a.coeffs hr hv hh hk hj
  have nn := (norm_nonneg _).trans σ
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linarith only [b,top,τ,pow_le_pow_left₀ (norm_nonneg _) σ 2]
  · linarith only [c,cu,υ,mul_le_mul_of_nonneg_left σ (norm_nonneg p.b),
      mul_le_mul σ τ (norm_nonneg _) nn]
  · linarith only [e,lin,mul_le_mul_of_nonneg_left υ (norm_nonneg p.b),
      mul_le_mul_of_nonneg_left τ (norm_nonneg p.c),
      mul_le_mul_of_nonneg_left σ (norm_nonneg p.d),
      mul_le_mul τ υ (norm_nonneg _) (mul_nonneg hk nn)]

theorem Evaluation.column (a : Evaluation p r v h 2 4)
    (hr : r ≤ 0.714*0.104) (hv : v ≤ 0.535*7.82)
    (hh : 0 ≤ h) (hd : ‖p.d‖ ≤ 1+‖p.b‖+‖p.c‖+‖p.e‖) :
    Columns p.box h := by
  obtain ⟨b,c,e⟩ := a.transfer hr hv hh (by norm_num) (by norm_num)
  refine ⟨b,c,?_⟩
  dsimp only [Quintic.box]
  linarith only [e,mul_le_mul_of_nonneg_right hd (show 0 ≤ S h by unfold S; positivity)]

private theorem diffBound {x y : ℂ} {z : ℝ} (hz : 0 ≤ z)
    (h : ‖x‖^2 + ‖y‖^2 ≤ z^2) : ‖x-y‖ ≤ 1.414214*z := by
  have u : (‖x‖+‖y‖)^2 ≤ (1.414214*z)^2 := by
    linarith only [sq_nonneg (‖x‖-‖y‖),h,sq_nonneg z]
  exact (norm_sub_le x y).trans (le_of_sq_le_sq u (by positivity))

theorem Evaluation.operator (a : Evaluation p r v (1/1.35) 1.414214 2)
    (hr : r ≤ 0.714*0.104) (hv : v ≤ 0.535*7.82) (hd : p.d = -1)
    (pair : ‖p.n4‖^2+‖p.n0‖^2 ≤ (v*(1/1.35)^2)^2) :
    OperatorBounds p.box := by
  obtain ⟨b,c,e⟩ := a.transfer hr hv (by norm_num) (by norm_num) (by norm_num)
  rw [hd,norm_neg,norm_one] at e
  obtain ⟨σ,τ,υ,_⟩ := a.coeffs hr hv (by norm_num) (by norm_num) (by norm_num)
  have ep := diffBound ((norm_nonneg _).trans a.top) pair
  have y : v*(1/1.35)^2 ≤ Y (1/1.35) := mul_le_mul_of_nonneg_right hv (sq_nonneg _)
  refine ⟨b,c,?_,?_⟩ <;> dsimp only [Quintic.box]
  · linarith only [e]
  · linarith only [p.endpoints hd,ep,y,τ,pow_le_pow_left₀ (norm_nonneg _) σ 2,
      pow_le_pow_left₀ (norm_nonneg _) υ 2,mul_le_mul_of_nonneg_left υ (norm_nonneg p.c),
      mul_le_mul_of_nonneg_left σ (norm_nonneg p.e)]

/-- Raw analytic and coordinate data in two choices of affine chart.
The small-root improvement is available only after locating a root.
The operator inequality is available only on the intermediate box. -/
def ChartEvidence (initial normalized : Box) (g f var : ℝ) : Prop :=
  ∃ (m : Bombieri g f var) (p q : Quintic),
    p.box = initial ∧ q.box = normalized ∧
    (∃ z : ℂ, ‖z‖ = 1 ∧ p.eval z = 0) ∧
    Evaluation p m.R3 m.R5 (6/5) 2 4 ∧
    ((∃ z : ℂ, ‖z‖ < 0.16 ∧ p.eval z = 0) → Evaluation p m.R3 m.R5 0.801 2 4) ∧
    (0.7615 < ‖p.d‖ → ∃ a : ℂ, a^4 = -p.d ∧ q.b*a^2 = p.b ∧
      q.c*a^3 = p.c ∧ q.e*a^5 = p.e ∧ q.d = -1) ∧
    (q.box.within 0.083 0.172 0.041 →
      Evaluation q m.R3 m.R5 (1/1.35) 1.414214 2 ∧
      ‖q.n4‖^2 + ‖q.n0‖^2 ≤ (m.R5*(1/1.35)^2)^2)

theorem ChartEvidence.enclose {i n : Box} {g f var : ℝ} (a : ChartEvidence i n g f var)
    (hg : g < 0.104) (hf : f < 7.82) (hv : var < 0.00554) :
    n.within 0.045 0.064 0.0135 := by
  obtain ⟨m,p,q,_,rfl,⟨z,hz,h⟩,coarse,fine,norm,op⟩ := a
  obtain ⟨hr,hy⟩ := m.bounds hg hf hv
  obtain ⟨lo,hi⟩ := rootBounds (b:=p.b) (c:=p.c) (d:=p.d) (e:=p.e) hz h
  obtain ⟨b,c,e⟩ := firstBox (coarse.column hr hy (by norm_num) hi)
  have s := smallRoot b c e lo
  have sec := (fine s).column hr hy (by norm_num) hi
  have hd : 0.7615 < ‖p.d‖ := (secondBox sec).2.trans_le lo
  obtain ⟨u,hu,ub,uc,ue,qd⟩ := norm hd
  have scaled : Rescaled p.box q.box := by
    refine ⟨‖u‖,norm_nonneg _,?_,?_,?_,?_⟩
    · rw [← norm_pow,hu,norm_neg]; exact lo
    · simp only [Quintic.box]; rw [← norm_pow,← norm_mul,ub]
    · simp only [Quintic.box]; rw [← norm_pow,← norm_mul,uc]
    · simp only [Quintic.box]; rw [← norm_pow,← norm_mul,ue]
  obtain ⟨v,pair⟩ := op (rescale sec scaled)
  exact tighten (v.operator hr hy qd pair)

#print axioms ChartEvidence.enclose
end
end Bolza
