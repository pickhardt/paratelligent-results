import TrialProjection
import IntegralBounds

/-! # From the one-sided integral enclosures to the variation coefficients

The raw integrals are those of the explicit trial program. The assumptions
are the analytic replacement estimates in §6.5 and their application to the
geometric trial fields. -/

namespace Bolza
noncomputable section
set_option maxHeartbeats 2000000

/-- The component norms and contractions are fixed by the exact real
integrals. The geometric replacement inequalities below use these values. -/
structure TrialIntegrals where
  f : ℝ
  h : ℝ
  q : ℝ
  I₄ : ℝ
  I₆ : ℝ
  I₇ : ℝ
  I₈ : ℝ
  I₉ : ℝ
  identify : f = Cub.nf ∧ h = Cub.nh ∧ q = Cub.nq ∧ I₄ = Cub.I 4 ∧
    I₆ = Cub.I 6 ∧ I₇ = Cub.I 7 ∧ I₈ = Cub.I 8 ∧ I₉ = Cub.I 9

def Cub.actual : TrialIntegrals :=
  ⟨Cub.nf, Cub.nh, Cub.nq, Cub.I 4, Cub.I 6, Cub.I 7, Cub.I 8, Cub.I 9,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem TrialIntegrals.unique (v : TrialIntegrals) : v = Cub.actual := by
  rcases v with ⟨f,h,q,a,b,c,d,e,ef,eh,eq,ea,eb,ec,ed,ee⟩
  subst_vars
  rfl

theorem TrialIntegrals.pos (v : TrialIntegrals) : 0 ≤ v.f ∧ 0 ≤ v.h ∧ 0 ≤ v.q := by
  rw [v.identify.1,v.identify.2.1,v.identify.2.2.1]
  exact ⟨Real.sqrt_nonneg _,Real.sqrt_nonneg _,Real.sqrt_nonneg _⟩

theorem TrialIntegrals.first (v : TrialIntegrals) : 0.46147 ≤ 3*v.f^2 ∧ 3*v.f^2 ≤ 0.46148 := by
  rw [v.identify.1,Cub.nf_sq]
  exact Cub.I0

theorem TrialIntegrals.even (v : TrialIntegrals) : 1.38106 ≤ 2*v.h^2 ∧ 2*v.h^2 ≤ 1.38107 := by
  rw [v.identify.2.1,Cub.nh_sq]
  exact Cub.I3

theorem TrialIntegrals.beltrami (v : TrialIntegrals) :
    0.011729 ≤ 3*v.q^2 ∧ 3*v.q^2 ≤ 0.011730 := by
  rw [v.identify.2.2.1,Cub.nq_sq]
  exact Cub.I5

theorem TrialIntegrals.energy (v : TrialIntegrals) : v.I₄ ≤ 11.39317 := by
  rw [v.unique]
  exact Cub.I4.2

theorem TrialIntegrals.signed (v : TrialIntegrals) : 0.05773422 ≤ v.I₆ := by
  rw [v.unique]
  exact Cub.I6.1

theorem TrialIntegrals.weighted (v : TrialIntegrals) : v.I₇ ≤ 0.00035656 := by
  rw [v.unique]
  exact Cub.I7.2

theorem TrialIntegrals.density (v : TrialIntegrals) : v.I₈ ≤ 0.00004857 := by
  rw [v.unique]
  exact Cub.I8.2

theorem TrialIntegrals.coupling (v : TrialIntegrals) : 0.195705 ≤ v.I₉ := by
  rw [v.unique]
  exact Cub.I9.1

theorem TrialIntegrals.norms (v : TrialIntegrals) :
    (0.39220 ≤ v.f ∧ v.f ≤ 0.39221) ∧ (0.83098 ≤ v.h ∧ v.h ≤ 0.831) ∧
    (0.06252 ≤ v.q ∧ v.q ≤ 0.06254) := by
  obtain ⟨f,h,q⟩ := v.pos
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · nlinarith only [f,v.first.1]
  · nlinarith only [v.first.2]
  · nlinarith only [h,v.even.1]
  · nlinarith only [v.even.2]
  · nlinarith only [q,v.beltrami.1]
  · nlinarith only [v.beltrami.2]

structure TrialCoefficients (lam : ℝ) where
  raw : TrialIntegrals
  loss : ProjectionLoss raw.q
  c₁ : ℝ
  T : ℝ
  W : ℝ
  β : ℝ
  A : ℝ
  compression : raw.I₆/(3*raw.q*raw.f^2)-8*loss.q-8*0.535*loss.f ≤ c₁
  weighted : T ≤ raw.I₇/(raw.q^2*raw.f^2)+8*loss.m+8*0.096*loss.f
  center : W ≤ lam*(raw.I₈/(raw.q^2*raw.f^2)+loss.m+2*0.096*loss.f-1/(4*Real.pi))
  coupling : raw.I₉/(raw.q*raw.f*raw.h) -
    6*(6*loss.q+3*0.535*loss.f+4*0.535*loss.e) ≤ β
  energy : A ≤ (raw.I₄/(2*raw.h^2)-lam+6*loss.e)/3

theorem TrialCoefficients.bounds {lam : ℝ} (c : TrialCoefficients lam)
    (hl : 3.838886 ≤ lam) (hu : lam ≤ 3.838889) :
    1.991 ≤ c.c₁ ∧ c.T ≤ 0.595 ∧ c.W ≤ 0.00586 ∧ 9.58014 ≤ c.β ∧ c.A ≤ 1.47128 := by
  obtain ⟨⟨f,F⟩,⟨h,H⟩,⟨q,Q⟩⟩ := c.raw.norms
  obtain ⟨e,d,j,m⟩ := c.loss.bounds q
  have fp : 0 < c.raw.f := by linarith only [f]
  have qp : 0 < c.raw.q := by linarith only [q]
  have hp : 0 < c.raw.h := by linarith only [h]
  have denom : 0 < c.raw.q^2*c.raw.f^2 := by positivity
  have floor := mul_le_mul (pow_le_pow_left₀ (by norm_num) q 2)
    (pow_le_pow_left₀ (by norm_num) f 2) (by norm_num) (sq_nonneg _)
  refine ⟨?_,?_,?_,?_,?_⟩
  · have v : 2 ≤ c.raw.I₆/(3*c.raw.q*c.raw.f^2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [c.raw.signed,mul_le_mul Q (pow_le_pow_left₀ fp.le F 2)
        (sq_nonneg _) (by norm_num)]
    linarith only [v,c.compression,d,j]
  · have v : c.raw.I₇/(c.raw.q^2*c.raw.f^2) ≤ 0.594 := by
      apply (div_le_iff₀ denom).mpr
      linarith only [floor,c.raw.weighted]
    linarith only [c.weighted,v,d,m]
  · have v : c.raw.I₈/(c.raw.q^2*c.raw.f^2) ≤ 0.0809 := by
      apply (div_le_iff₀ denom).mpr
      linarith only [floor,c.raw.density]
    have mean : 0.07957 ≤ 1/(4*Real.pi) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [Real.pi_lt_d4]
    have term : c.raw.I₈/(c.raw.q^2*c.raw.f^2)+c.loss.m+2*0.096*c.loss.f-1/(4*Real.pi)
        ≤ 0.00134 := by linarith only [v,m,d,mean]
    linarith only [c.center,mul_le_mul_of_nonneg_left term (show 0 ≤ lam by linarith only [hl]),hu]
  · have top := mul_le_mul Q F fp.le (by norm_num)
    have v : 9.60 ≤ c.raw.I₉/(c.raw.q*c.raw.f*c.raw.h) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [c.raw.coupling,mul_le_mul top H hp.le (by norm_num)]
    linarith only [v,c.coupling,j,d,e]
  · have v : c.raw.I₄/(2*c.raw.h^2) ≤ 8.25 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [c.raw.energy,c.raw.even.1]
    linarith only [v,c.energy,hl,e]

end
end Bolza
