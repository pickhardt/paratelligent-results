import TrialMass

/-! # The corrected modes and the seven energy terms in §§5.2–5.3

We compute the correction mass from the diagonal tensor of §6.3.
This bypasses a separate lower bound on the spectrum of its complement. -/

namespace Bolza
noncomputable section
set_option maxHeartbeats 2000000

def gamma : ℝ := 0.725755
def trialCost : ℝ := gamma^2 * 1.47128 - 2*gamma*9.58014/9
def energyError : ℝ :=
  let M := (0.535 : ℝ)
  let D := (0.287 : ℝ)
  let C := (3.2 : ℝ)
  let p := (2.2 : ℝ)
  let a := (0.436 : ℝ)
  let T := (0.04 : ℝ)
  2*M*C*p + 8*C*a + 2*D*p + 6*M*C*0.2975 + 4*M*a + 2*M*T*D*p +
    2*D/(1-M*T)*(0.546+0.795*T)^2

def strongCost : ℝ := 3.841 * (2*0.287/(1-0.535*0.04)+0.287)

theorem trial_bounds :
    trialCost < -0.770 ∧ energyError < 25 ∧ massError < 15 ∧
    strongCost - 1.09*3.2 < -0.13 := by
  norm_num [trialCost, gamma, energyError, massError, strongCost]

/-- Squared coefficients in the two orthonormal trial modes. The inputs
are the coordinates of w divided by t. -/
def tensorNorm (i j k : ℝ) :=
  ((-Real.sqrt 3/2)*i)^2+(-i/2)^2+((-Real.sqrt 3/2)*j)^2+(j/2)^2+k^2

theorem tensorNorm_eq (i j k : ℝ) : tensorNorm i j k = i^2 + j^2 + k^2 := by
  unfold tensorNorm
  simp only [mul_pow,div_pow,neg_sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

/-- B and p are the averaged squared norm and energy of the correction
divided by t². A is its normalized energy shift as defined in §6.5. -/
structure Correction (w B p lam A : ℝ) where
  i : ℝ
  j : ℝ
  k : ℝ
  coordinates : w^2 = i^2 + j^2 + k^2
  gram : 3*B = gamma^2*tensorNorm i j k
  energy : p = (lam+3*A)*B
  pos : 0 ≤ p

theorem Correction.bounds {w B p lam A : ℝ} (c : Correction w B p lam A)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (lu : lam ≤ 3.838889) (a : A ≤ 1.47128) :
    0 ≤ B ∧ B ≤ 0.37 ∧ p ≤ 2.2 ∧ p - lam*B = gamma^2*A*w^2 := by
  have g := c.gram
  rw [tensorNorm_eq,← c.coordinates] at g
  have N : 0 ≤ B := by linarith only [g,mul_nonneg (sq_nonneg gamma) (sq_nonneg w)]
  have upper : B ≤ 0.18 := by
    unfold gamma at g
    linarith only [g,pow_le_pow_left₀ hw hw' 2]
  refine ⟨N,by linarith only [upper],?_,?_⟩
  · linarith only [c.energy,mul_le_mul_of_nonneg_right lu N,
      mul_le_mul_of_nonneg_right a N,upper]
  · linarith only [c.energy,congrArg (fun j : ℝ => A*j) g]

/-- Weighted gradient norms F and G of φ and ψ, divided respectively by t
and t². Each row of the energy expansion is divided by t⁴. The fourth row
splits into the contributions from e₊ Bᵥ and e₋ B𝓌. The variable a controls
the mixed product of μᵥ∇φ and μ𝓌∇ψ via Cauchy–Schwarz. -/
structure EnergyTerms (t z p H : ℝ) where
  F : ℝ
  G : ℝ
  a : ℝ
  e₁ : ℝ
  e₂ : ℝ
  e₃ : ℝ
  e₄v : ℝ
  e₄w : ℝ
  e₅ : ℝ
  e₆ : ℝ
  e₇ : ℝ
  pos : 0 ≤ F ∧ 0 ≤ G
  first : F^2 = H
  second : G^2 ≤ 0.287*p
  mixed : a^2 ≤ H*0.287*p
  variation : e₁ ≤ 2*0.535*z*p
  odd : e₂ ≤ 8*z*a
  pure : e₃ = 2*G^2
  even_v : e₄v ≤ 2*0.535*z*H
  even_w : e₄w ≤ 4*0.535*z*H
  bilinear : e₅ ≤ 4*0.535*F*G
  quadratic : e₆ ≤ 2*0.535*t*G^2
  tail : e₇*(1-0.535*t) ≤ 2*0.287*(F+t*G)^2

def EnergyTerms.sum {t z p H : ℝ} (c : EnergyTerms t z p H) : ℝ :=
  c.e₁+c.e₂+c.e₃+(c.e₄v+c.e₄w)+c.e₅+c.e₆+c.e₇

theorem EnergyTerms.bound {t z p H : ℝ} (c : EnergyTerms t z p H)
    (ht : 0 ≤ t) (hT : t ≤ 0.04) (hz : 0 ≤ z) (hz' : z ≤ 3.2)
    (hp : 0 ≤ p) (hp' : p ≤ 2.2) (hh : H ≤ 0.2975) :
    c.sum ≤ energyError := by
  have F : c.F ≤ 0.546 := by nlinarith only [c.first,hh]
  have G : c.G ≤ 0.795 := by nlinarith only [c.second,hp']
  have a : c.a ≤ 0.436 := by
    nlinarith only [c.mixed,mul_le_mul hh hp' hp (by norm_num)]
  have vg : c.F + t*c.G ≤ 0.546 + 0.795*0.04 := by
    linarith only [F,mul_le_mul hT G c.pos.2 (by norm_num)]
  have vv := pow_le_pow_left₀ (add_nonneg c.pos.1 (mul_nonneg ht c.pos.2)) vg 2
  have tail : c.e₇ ≤ 2*0.287/(1-0.535*0.04)*(0.546+0.795*0.04)^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-0.535*t by linarith only [hT])
    linarith only [c.tail,vv,hT]
  have H₀ : 0 ≤ H := c.first ▸ sq_nonneg c.F
  unfold sum energyError
  linarith only [tail,c.variation,c.odd,c.pure,c.even_v,c.even_w,c.bilinear,
    c.quadratic,c.second,hp',hz',mul_le_mul hz' hp' hp (by norm_num),
    mul_le_mul_of_nonneg_left a hz,mul_le_mul hz' hh H₀ (by norm_num),
    mul_le_mul F G c.pos.2 (by norm_num),mul_le_mul hT c.second (sq_nonneg _) (by norm_num)]

end
end Bolza
