import RadialDensity
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The conformal factor and the centered mass in §§5.3–5.4

All norms below are scalar data from the fixed metric, divided by the
indicated powers of the positive deformation size. Geometric inputs are
isolated from the estimates on these numbers. -/

namespace Bolza
noncomputable section
set_option maxHeartbeats 1500000

def massError : ℝ :=
  let D := (0.287 : ℝ)
  let T := (0.04 : ℝ)
  3.841*(0.566*2 + 0.689*(3.43+0.17) + 0.37*D/(1-D*T^2) +
    D^2*(1+0.37*T^2)/(1-D*T^2)^2)

/-- Pointwise remainder from the maximum principle, with h = 2u. -/
theorem pointwiseGamma {t e h : ℝ} (ht : 0 ≤ t) (hT : t ≤ 0.04)
    (he : 0 ≤ e) (ed : e ≤ 0.287*t^2) (hu : 0 ≤ h)
    (upper : (1-0.287*t^2)*Real.exp h ≤ 1) :
    |(1-e)*(Real.exp h-1)-h| ≤ 0.083*t^4 := by
  have ht₂ := pow_le_pow_left₀ ht hT 2
  have ex := Real.add_one_le_exp h
  have ex' := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-h)) (Real.exp_pos h).le
  rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos h).ne'] at ex'
  have b : Real.exp h - 1 ≤ 0.289*t^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-0.287*t^2 by linarith only [ht₂])
    linarith only [upper, mul_le_mul_of_nonneg_right ht₂ (sq_nonneg t), sq_nonneg t]
  have non : 0 ≤ Real.exp h - 1 := by linarith only [hu,ex]
  have est : Real.exp h - 1 - h ≤ (Real.exp h-1)*(0.287*t^2) := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos h)
    linarith only [ex',mul_le_mul_of_nonneg_right upper non]
  have sq := pow_nonneg ht 4
  have top := mul_le_mul_of_nonneg_right b (show 0 ≤ (0.287:ℝ)*t^2 by positivity)
  apply abs_le.mpr
  constructor
  · linarith only [sq,top,ex,mul_le_mul_of_nonneg_right ed non]
  · linarith only [sq,top,est,mul_nonneg he non]

/-- Normalizations are u/t², ∇u/t², Γ/t⁴, e₋/t³, S/t, S₊/t²,
∇u₋/t³, r/t³ and r₊/t⁴ respectively. z = x/t², w = y/t. -/
structure ConformalData (t z w : ℝ) where
  u : ℝ
  g : ℝ
  G : ℝ
  odd : ℝ
  s : ℝ
  plus : ℝ
  minus : ℝ
  r : ℝ
  even : ℝ
  g₀ : 0 ≤ g
  s₀ : 0 ≤ s
  /-- At a maximum of |Γ| use the pointwise maximum principle, then
  compare the L² norm to the supremum on area 4π. -/
  e : ℝ
  h : ℝ
  maximum : 0 ≤ e ∧ e ≤ 0.287*t^2 ∧ 0 ≤ h ∧ (1-0.287*t^2)*Real.exp h ≤ 1
  area : G*t^4 ≤ Real.sqrt (4*Real.pi) * |(1-e)*(Real.exp h-1)-h|
  /-- Weak curvature equation tested against u. -/
  test : (1-0.535*0.04)/(1+0.535*0.04)*g^2 ≤
    0.535*u-2*(1-0.287*0.04^2)*u^2
  split : odd ≤ 2*0.535*z*w
  total : s*(1-0.535*t) ≤ 2*0.535*(1-0.535*t)+2*0.287*t
  linear : plus*(1-0.535*t) ≤ 2*0.535*z*(1-0.535*t)+2*0.287
  /-- Resolvent bounds on the odd gradient and both residuals. -/
  odd_grad : minus ≤ 0.354*(odd+G*t)+s*g
  residual : r ≤ G*t+0.708*s*g
  pair : even ≤ G+0.708*(plus*g+s*minus)

theorem ConformalData.bounds {t z w : ℝ} (c : ConformalData t z w)
    (pos : 0 < t) (hT : t ≤ 0.04) (hz : z ≤ 3.2) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    c.odd ≤ 3.43 ∧ c.r ≤ 0.17 ∧ c.even ≤ 2 := by
  have ht := pos.le
  have G : c.G ≤ 0.30 := by
    obtain ⟨he,ed,hu,upper⟩ := c.maximum
    have root : Real.sqrt (4*Real.pi) ≤ 3.545 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [Real.pi_lt_d4]⟩
    have major := mul_le_mul root (pointwiseGamma ht hT he ed hu upper) (abs_nonneg _) (by norm_num)
    apply le_of_mul_le_mul_right _ (pow_pos pos 4)
    linarith only [major,c.area,pow_nonneg ht 4]
  have grad : c.g ≤ 0.195 := by
    by_contra! neg
    nlinarith only [c.test, sq_nonneg (c.u-0.134), neg]
  have den : 0 < 1-0.535*t := by linarith only [hT]
  have s : c.s ≤ 1.10 := by
    apply le_of_mul_le_mul_right _ den
    linarith only [c.total,hT]
  have sp : c.plus ≤ 4.02 := by
    apply le_of_mul_le_mul_right _ den
    linarith only [c.linear,hT,mul_le_mul_of_nonneg_right hz den.le]
  have odd : c.odd ≤ 3.43 := by
    linarith only [c.split,hw',mul_le_mul_of_nonneg_right hz hw]
  have g := mul_le_mul_of_nonneg_right G ht
  have sg := mul_le_mul s grad c.g₀ (by norm_num)
  have minus : c.minus ≤ 1.44 := by linarith only [c.odd_grad,odd,g,hT,sg]
  refine ⟨odd,by linarith only [c.residual,g,hT,sg],?_⟩
  linarith only [c.pair,G,mul_le_mul sp grad c.g₀ (by norm_num),
    mul_le_mul_of_nonneg_left minus c.s₀,s]


/-- Terms in the centered mass identity. The four signed errors are
normalized by t⁴. The norm of the mixed product is normalized by t,
and δ bounds the density deviation divided by t². -/
structure MassPairings (t z w B lam M mean W n : ℝ) where
  conf : ConformalData t z w
  P : ℝ
  P₂ : ℝ
  mixed : ℝ
  δ : ℝ
  R : ℝ
  r₁ : ℝ
  r₂ : ℝ
  r₃ : ℝ
  r₄ : ℝ
  disk : Real.pi*P ≤ 1
  norm : P₂^2 ≤ P
  product : mixed^2 ≤ 4*P*B
  density : δ*(1-0.287*t^2) ≤ 0.287
  positive : 0 ≤ P₂ ∧ 0 ≤ mixed ∧ 0 ≤ δ
  /-- Polynomial and projected density at a maximum of |F*−1/(4π)|.
  The polynomial interval comes from the radial coefficient check. -/
  raw : ℝ
  projected : ℝ
  point : ℂ
  inside : ‖point‖^2 ≤ 0.17
  sample : raw = Radial.density point n
  contract : R ≤ |projected-1/(4*Real.pi)|
  even : r₁ ≤ P₂*conf.even
  odd : r₂ ≤ mixed*(conf.odd+conf.r)
  quadratic : r₃ ≤ B*δ
  center : r₄ ≤ δ^2*(1+B*t^2)
  correction : r₄*t^4 = 4*Real.pi*mean^2
  identity : lam*(1+B*t^2-M) = (W+lam*R)*t^2+lam*(r₁+r₂+r₃)*t^4

theorem MassPairings.bound {t z w B lam M mean W n : ℝ} (c : MassPairings t z w B lam M mean W n)
    (pos : 0 < t) (hT : t ≤ 0.04) (hz : z ≤ 3.2) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hB : 0 ≤ B) (hB' : B ≤ 0.37) (hl : 0 ≤ lam) (hu : lam ≤ 3.838889)
    (hW : W ≤ 0.00586) (loss : |c.projected-c.raw| ≤ 0.000002)
    (normQ : 0.011729 ≤ 3*n^2 ∧ 3*n^2 ≤ 0.011730) :
    lam*(1+B*t^2-(M-4*Real.pi*mean^2)) ≤ (0.00586+0.060015)*t^2 + massError*t^4 := by
  have ht := pos.le
  obtain ⟨odd,res,ev⟩ := c.conf.bounds pos hT hz hw hw'
  obtain ⟨hp,hm,hd⟩ := c.positive
  have P : c.P ≤ 0.32 := by
    apply le_of_mul_le_mul_left _ Real.pi_pos
    linarith only [c.disk,Real.pi_gt_d2]
  have P₂ : c.P₂ ≤ 0.566 := by nlinarith only [c.norm,P]
  have mixed : c.mixed ≤ 0.689 := by
    nlinarith only [c.product,mul_le_mul P hB' hB (by norm_num)]
  have ht₂ := pow_le_pow_left₀ ht hT 2
  have δ : c.δ ≤ 0.287/(1-0.287*0.04^2) := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 1-0.287*0.04^2)).mpr
    linarith only [c.density, mul_le_mul_of_nonneg_left ht₂ hd]
  have q := mul_le_mul hB' δ hd (by norm_num)
  have cen := mul_le_mul (pow_le_pow_left₀ hd δ 2)
    (add_le_add_right (mul_le_mul hB' ht₂ (sq_nonneg t) (by norm_num)) 1)
    (by positivity) (sq_nonneg _)
  have err : 3.841*(c.r₁+c.r₂+c.r₃+c.r₄) ≤ massError := by
    unfold massError
    linarith only [c.even,c.odd,c.quadratic,c.center,cen,q,
      mul_le_mul_of_nonneg_left ev hp,P₂,
      mul_le_mul_of_nonneg_left (add_le_add odd res) hm,mixed]
  have prod : lam*(c.r₁+c.r₂+c.r₃+c.r₄) ≤ massError := by
    rcases le_total 0 (c.r₁+c.r₂+c.r₃+c.r₄) with pos|neg
    · exact (mul_le_mul_of_nonneg_right (show lam ≤ 3.841 by linarith only [hu]) pos).trans err
    · exact (mul_nonpos_of_nonneg_of_nonpos hl neg).trans (by norm_num [massError])
  have radial : 0.0641 ≤ c.raw ∧ c.raw ≤ 0.09519 := by
    rw [c.sample]
    exact Radial.bounds c.point c.inside normQ.1 normQ.2
  have contract : c.R ≤ 0.01563 := by
    have low : 0.07957 ≤ 1/(4*Real.pi) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [Real.pi_lt_d4])
    have high : 1/(4*Real.pi) ≤ 0.07959 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [Real.pi_gt_d4])
    apply c.contract.trans
    apply abs_le.mpr
    exact ⟨by linarith only [radial.1,high,(abs_le.mp loss).1],
      by linarith only [radial.2,low,(abs_le.mp loss).2]⟩
  have main : W+lam*c.R ≤ 0.00586+0.060015 := by
    linarith only [hW,hu,mul_le_mul_of_nonneg_left contract hl]
  have centered : lam*(1+B*t^2-(M-4*Real.pi*mean^2)) =
      (W+lam*c.R)*t^2+lam*(c.r₁+c.r₂+c.r₃+c.r₄)*t^4 := by
    linarith only [c.identity,congrArg (fun a : ℝ => lam*a) c.correction]
  rw [centered]
  exact add_le_add (mul_le_mul_of_nonneg_right main (sq_nonneg t))
    (mul_le_mul_of_nonneg_right prod (pow_nonneg ht _))

end
end Bolza
