import TrialEnergy
import TrialCoeffs

/-! # From trial functions to the two Rayleigh comparisons

The deformation is described by x = |v|, y = |w|. In the corrected branch
we use the bounded ratios z = x/t² and w = y/t. All scalar geometric
identities are explicit fields, including the Rayleigh principle itself. -/

namespace Bolza
noncomputable section
set_option maxHeartbeats 3000000

/-- The intermediate conclusion gives two inequalities on the
Rayleigh numerator, before dividing by the centered mass. No strict decrease
or eigenvalue ordering is assumed. d is the signed difference of eigenvalues. -/
def RayleighData (d t : ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ t^2 = x^2 + y^2 ∧
   (3.2*t^2 ≤ x → ∃ m a b c : ℝ, 1-0.287*t^2 ≤ m ∧ m*(1-0.287*t^2) ≤ 1+0.37*t^2 ∧
      a ≤ b ∧ a ≤ c ∧ a+b+c = 0 ∧ 2*(1.991*x)^2 ≤ a^2+b^2+c^2 ∧
      d*m ≤ a + strongCost*t^2) ∧
   (x < 3.2*t^2 → ∃ m : ℝ, 1-0.287*t^2 ≤ m ∧ m*(1-0.287*t^2) ≤ 1+0.37*t^2 ∧
      d*m ≤ trialCost*y^2 + (0.595+0.00586+0.060015)*t^2 +
        (energyError+massError)*t^4)

/-- M and E are the uncentered mass and energy in the deformed metric,
averaged over either one or three test functions. c is the root mean square
of their deformed means. N is the uncentered mass in the original metric.
The lower density comparison is applied to the functions with their
deformed means subtracted, the upper comparison to the original functions. -/
structure TrialForm (target t N : ℝ) where
  M : ℝ
  E : ℝ
  c : ℝ
  lower : (1-0.287*t^2)*(N+4*Real.pi*c^2) ≤ M-4*Real.pi*c^2
  upper : M*(1-0.287*t^2) ≤ N
  rayleigh : target*(M-4*Real.pi*c^2) ≤ E

def TrialForm.mass {target t N : ℝ} (a : TrialForm target t N) := a.M-4*Real.pi*a.c^2

theorem TrialForm.comparison {target t N : ℝ} (a : TrialForm target t N)
    (ht : 0 ≤ t) (hT : t ≤ 0.04) (lo : 1 ≤ N) (hi : N ≤ 1+0.37*t^2) :
    1-0.287*t^2 ≤ a.mass ∧ a.mass*(1-0.287*t^2) ≤ 1+0.37*t^2 := by
  have p : 0 ≤ 1-0.287*t^2 := by linarith only [pow_le_pow_left₀ ht hT 2]
  have c : 0 ≤ 4*Real.pi*a.c^2 := by positivity
  unfold mass
  constructor
  · have step := mul_le_mul_of_nonneg_left
      (show 1 ≤ N+4*Real.pi*a.c^2 by linarith only [lo,c]) p
    linarith only [step,a.lower]
  · exact (mul_le_mul_of_nonneg_right (sub_le_self a.M c) p).trans (a.upper.trans hi)

/-- The three signed off-diagonal entries for the basis deformations
are i,j,−k. F is the sum of the three squared Frobenius norms. -/
structure FirstTrial (target lam t x c₁ : ℝ) where
  form : TrialForm target t 1
  a : ℝ
  b : ℝ
  c : ℝ
  i : ℝ
  j : ℝ
  k : ℝ
  F : ℝ
  eigen : a ≤ b ∧ a ≤ c
  trace : a+b+c = 0
  signed : i+j-k = 3*c₁
  offDiagonal : 2*(i^2+j^2+k^2) ≤ F
  invariant : 3*(a^2+b^2+c^2) = F*x^2
  metric : (form.E-lam-a)*(1-0.535*t) ≤ 2*0.287*lam*t^2

theorem FirstTrial.frobenius {target lam t x c₁ : ℝ} (f : FirstTrial target lam t x c₁)
    (hc : 1.991 ≤ c₁) : 2*(1.991*x)^2 ≤ f.a^2+f.b^2+f.c^2 := by
  have signed : (f.i+f.j-f.k)^2 = (3*c₁)^2 := congrArg (fun z : ℝ => z^2) f.signed
  have sq : 1.991^2 ≤ c₁^2 := pow_le_pow_left₀ (by norm_num) hc 2
  have h : 6*1.991^2 ≤ f.F := by
    linarith only [signed,sq,f.offDiagonal,sq_nonneg (f.i-f.j),
      sq_nonneg (f.i+f.k),sq_nonneg (f.j+f.k)]
  linarith only [f.invariant,mul_le_mul_of_nonneg_right h (sq_nonneg x)]

theorem FirstTrial.numerator {target lam t x c₁ : ℝ} (f : FirstTrial target lam t x c₁)
    (hT : t ≤ 0.04) (hl : 0 ≤ lam) (hu : lam ≤ 3.838889)
    (low : 1-0.287*t^2 ≤ f.form.mass) :
    (target-lam)*f.form.mass ≤ f.a + strongCost*t^2 := by
  have l := mul_le_mul_of_nonneg_right hu (sq_nonneg t)
  have energy : f.form.E-lam-f.a ≤ 3.841*(2*0.287/(1-0.535*0.04))*t^2 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-0.535*t by linarith only [hT])
    linarith only [l,f.metric,mul_le_mul_of_nonneg_right hT (sq_nonneg t),sq_nonneg t]
  have principle : target*f.form.mass ≤ f.form.E := f.form.rayleigh
  unfold strongCost
  linarith only [principle,energy,mul_le_mul_of_nonneg_left low hl,l,sq_nonneg t]

/-- Energy expansion at the corrected modes. The mixed term is determined
by the invariant coupling β and the identity for the center is in MassPairings. -/
structure CorrectedTrial {lam : ℝ} (c : TrialCoefficients lam) (target t x y : ℝ) where
  z : ℝ
  w : ℝ
  B : ℝ
  p : ℝ
  scaleX : x = z*t^2
  scaleY : y = w*t
  form : TrialForm target t (1+B*t^2)
  correction : Correction w B p lam c.A
  rows : EnergyTerms t z p (c.T/2)
  pairing : MassPairings t z w B lam form.M form.c c.W c.raw.q
  projected : |pairing.projected-pairing.raw| ≤ c.loss.m
  expand : form.E = lam+p*t^2-2*gamma*c.β/9*y^2+c.T*t^2+rows.sum*t^4

theorem CorrectedTrial.comparison {lam : ℝ} {c : TrialCoefficients lam} {target t x y : ℝ}
    (f : CorrectedTrial c target t x y) (ht : 0 < t) (hT : t ≤ 0.04)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : t^2 = x^2+y^2) (small : x < 3.2*t^2)
    (hl : 3.838886 ≤ lam) (hu : lam ≤ 3.838889) :
    1-0.287*t^2 ≤ f.form.mass ∧ f.form.mass*(1-0.287*t^2) ≤ 1+0.37*t^2 ∧
    (target-lam)*f.form.mass ≤ trialCost*y^2 + (0.595+0.00586+0.060015)*t^2 +
       (energyError+massError)*t^4 := by
  obtain ⟨_,hH,hW,hβ,hA⟩ := c.bounds hl hu
  have hw : 0 ≤ f.w := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [f.scaleY,hy]
  have hw' : f.w ≤ 1 := by
    apply le_of_mul_le_mul_right _ ht
    have : y ≤ t := by nlinarith only [ht,hxy,sq_nonneg x]
    linarith only [f.scaleY,this]
  have hz : 0 ≤ f.z := by
    apply le_of_mul_le_mul_right _ (pow_pos ht 2)
    linarith only [f.scaleX,hx]
  have hz' : f.z ≤ 3.2 := by
    apply le_of_mul_le_mul_right _ (pow_pos ht 2)
    linarith only [f.scaleX,small]
  obtain ⟨b,B,p,eq⟩ := f.correction.bounds hw hw' hu hA
  have h₀ : 0 ≤ lam := by linarith only [hl]
  have loss := (c.loss.bounds c.raw.norms.2.2.1).2.2.2
  have mass := f.pairing.bound ht hT hz' hw hw' b B h₀ hu hW (f.projected.trans loss) c.raw.beltrami
  have row := f.rows.bound ht.le hT hz hz' f.correction.pos p (by linarith only [hH])
  obtain ⟨l,u⟩ := f.form.comparison ht.le hT
    (by linarith only [mul_nonneg b (sq_nonneg t)])
    (by linarith only [mul_le_mul_of_nonneg_right B (sq_nonneg t)])
  refine ⟨l,u,?_⟩
  have adjust : (f.p-lam*f.B)*t^2 = gamma^2*c.A*y^2 := by
    rw [eq]
    linarith only [congrArg (fun u : ℝ => gamma^2*c.A*u^2) f.scaleY]
  have trial : (f.p-lam*f.B)*t^2 - 2*gamma*c.β/9*y^2 ≤ trialCost*y^2 := by
    rw [adjust]
    unfold trialCost gamma
    linarith only [mul_le_mul_of_nonneg_right hA (sq_nonneg y),
      mul_le_mul_of_nonneg_right hβ (sq_nonneg y)]
  have principle : target*f.form.mass ≤ f.form.E := f.form.rayleigh
  unfold TrialForm.mass at principle ⊢
  linarith only [trial,f.expand,principle,mass,mul_le_mul_of_nonneg_right hH (sq_nonneg t),
    mul_le_mul_of_nonneg_right row (pow_nonneg ht.le 4)]

def TrialData {lam : ℝ} (c : TrialCoefficients lam) (target t : ℝ) : Prop :=
  ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ t^2 = x^2 + y^2 ∧
    (3.2*t^2 ≤ x → Nonempty (FirstTrial target lam t x c.c₁)) ∧
    (x < 3.2*t^2 → Nonempty (CorrectedTrial c target t x y))

theorem TrialData.rayleigh {lam : ℝ} {c : TrialCoefficients lam} {target t : ℝ}
    (data : TrialData c target t) (ht : 0 < t) (hT : t ≤ 0.04)
    (hl : 3.838886 ≤ lam) (hu : lam ≤ 3.838889) :
    RayleighData (target-lam) t := by
  obtain ⟨x,y,hx,hy,hxy,hs,hw⟩ := data
  refine ⟨x,y,hx,hxy,?_,?_⟩
  · intro large
    obtain ⟨f⟩ := hs large
    obtain ⟨l,u⟩ := f.form.comparison ht.le hT le_rfl (by linarith only [sq_nonneg t])
    exact ⟨f.form.mass,f.a,f.b,f.c,l,u,f.eigen.1,f.eigen.2,f.trace,
      f.frobenius (c.bounds hl hu).1,f.numerator hT (by linarith only [hl]) hu l⟩
  · intro small
    obtain ⟨f⟩ := hw small
    exact ⟨f.form.mass,f.comparison ht hT hx hy hxy small hl hu⟩

end
end Bolza

#print axioms Bolza.TrialData.rayleigh
