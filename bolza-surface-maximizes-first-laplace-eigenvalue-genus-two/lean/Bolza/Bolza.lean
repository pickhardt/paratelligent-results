import Chart
import Period
import Thermal
import TrialComparison
import Weights
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spectral localization and the genus-two Bolza conjecture — partial formalization
All real variables in the reduction refer to the normalizations of manuscript v2.
The final theorem is CONDITIONAL. Its geometric and analytic hypotheses are explicit.
-/

namespace Bolza
noncomputable section
set_option maxHeartbeats 2000000

/-- The algebraic implication of vanishing brackets, valid even over an
arbitrary field of characteristic zero. The equations are the coefficient
identities of Section 3.1 after setting the third and fifth brackets to zero. -/
theorem vanishing {K : Type*} [Field K] [CharZero K]
    (b c d e σ τ υ : K)
    (q₂ : -40 * σ = 0) (q₁ : -40 * τ = 0) (q₀ : -40 * υ = 0)
    (n₄ : 198/5*b + 42*τ + 2016*σ^2 = 0)
    (n₃ : 396/5*c - 252/5*b*σ - 168*υ + 4032*σ*τ = 0)
    (n₁ : -396*e - 396/25*b*c - 252/5*b*υ + 336/5*c*τ -
      168*d*σ + 4032*τ*υ = 0) : b = 0 ∧ c = 0 ∧ e = 0 := by
  have hσ := (mul_eq_zero.mp q₂).resolve_left (by norm_num)
  have hτ := (mul_eq_zero.mp q₁).resolve_left (by norm_num)
  have hυ := (mul_eq_zero.mp q₀).resolve_left (by norm_num)
  subst σ τ υ
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero] at n₄ n₃
  have hb := (mul_eq_zero.mp n₄).resolve_left (by norm_num)
  have hc := (mul_eq_zero.mp n₃).resolve_left (by norm_num)
  subst b c
  simp only [mul_zero, zero_mul, sub_zero, add_zero] at n₁
  exact ⟨rfl, rfl, (mul_eq_zero.mp n₁).resolve_left (by norm_num)⟩

/-- One term retained in a positive linear combination of crossing equations.
The remainder includes integrals and all discarded summands. -/
def Witness (term target : ℝ) : Prop :=
  ∃ q c rest : ℝ, 0 < c ∧ 0 ≤ rest ∧ q + c * term + rest = 0 ∧ 0 < q + c * target

theorem retained {a b : ℝ} (w : Witness a b) : a < b := by
  obtain ⟨q,c,r,hc,hr,he,hm⟩ := w
  exact lt_of_mul_lt_mul_left (by linarith : c*a < c*b) hc.le

theorem crossing {H g f : ℝ}
    (w₀ : Witness H 0.66759)
    (w₃ : Witness ((g/42)^2) ((0.104/42)^2))
    (w₅ : Witness ((f/2970)^2) ((7.82/2970)^2)) :
    6*H-4 < 0.00554 ∧ g < 0.104 ∧ f < 7.82 := by
  refine ⟨by linarith [retained w₀], ?_, ?_⟩
  · nlinarith [retained w₃, sq_nonneg (g-0.104)]
  · nlinarith [retained w₅, sq_nonneg (f-7.82)]

/-! ## Section 5. The two Rayleigh comparisons. -/

/-- Section 6.5. For the three real eigenvalues of a traceless compression,
the Frobenius lower bound gives the first-order negative slope. -/
theorem splitting {a b c x : ℝ} (hab : a ≤ b) (hac : a ≤ c)
    (tr : a+b+c = 0) (frob : 2*(1.991*x)^2 ≤ a^2+b^2+c^2) :
    a ≤ -1.09*x := by
  have ha : a ≤ 0 := by linarith
  have ident : 6*a^2-(a^2+b^2+c^2) = 2*(b-a)*(c-a) := by
    rw [show c = -a-b by linarith]
    ring
  have h : a^2+b^2+c^2 ≤ 6*a^2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hac)
    linarith
  by_contra! hn
  have hp := mul_pos (show 0 < a + 1.09*x by linarith)
    (show 0 < 1.09*x-a by linarith)
  nlinarith [sq_nonneg x]

/-- Both trial spaces obey these bounds by comparison of area densities.
The numerator in the upper estimate allows the second trial's correction. -/
theorem centeredMass {m t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 0.04)
    (low : 1-0.287*t^2 ≤ m) (high : m*(1-0.287*t^2) ≤ 1+0.37*t^2) :
    0 < m ∧ m ≤ 1.002 := by
  have b := pow_le_pow_left₀ ht hu 2
  refine ⟨by linarith only [low,b], ?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < 1-0.287*t^2 by linarith only [b])
  linarith only [high,b]

theorem local_drop {d t : ℝ} (ht : 0 ≤ t) (hT : t ≤ 0.04)
    (data : RayleighData d t) : d ≤ -0.03*t^2 := by
  obtain ⟨x,y,hx,hxy,hs,hw⟩ := data
  obtain ⟨hc,he,hm,hf⟩ := trial_bounds
  have divide (m : ℝ) (pos : 0 < m) (size : m ≤ 1.002)
      (h : d*m ≤ -0.0322*t^2) : d ≤ -0.03*t^2 := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [h, sq_nonneg t, mul_le_mul_of_nonneg_right size (sq_nonneg t)]
  rcases le_or_gt (3.2*t^2) x with big | small
  · obtain ⟨m,a,b,c,hm₁,hm₂,hab,hac,tr,frob,h⟩ := hs big
    have slope := splitting hab hac tr frob
    obtain ⟨pos, size⟩ := centeredMass ht hT hm₁ hm₂
    apply divide m pos size
    linarith only [h, slope, big, sq_nonneg t, mul_le_mul_of_nonneg_right hf.le (sq_nonneg t)]
  · obtain ⟨m,hm₁,hm₂,h⟩ := hw small
    have hx2 := pow_le_pow_left₀ hx small.le 2
    have ht2 := pow_le_pow_left₀ ht hT 2
    have ht4 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg t)
    have hy := mul_le_mul_of_nonneg_right hc.le (sq_nonneg y)
    have hr := mul_le_mul_of_nonneg_right (add_le_add he.le hm.le) (pow_nonneg ht 4)
    obtain ⟨pos, size⟩ := centeredMass ht hT hm₁ hm₂
    apply divide m pos size
    have htotal : d*m ≤ -0.109*t^2 + 48*t^4 := by
      linarith only [h, hxy, hx2, hy, hr, sq_nonneg t, pow_nonneg ht 4]
    linarith only [htotal, ht4]

/-- The trace budget rules out any unaccounted contribution at least 0.12. -/
theorem heat_budget {trace known extra : ℝ} (hu : trace < 2.621)
    (hl : 2.508 < known) (ha : known + extra ≤ trace) : extra < 0.113 := by
  linarith

/-- A real spectral interval around the polynomial center lies wholly above
the global certificate threshold. -/

theorem spectral_threshold {lambdaB : ℝ} (h : center - 5/10000000 ≤ lambdaB) :
    3.838886 < lambdaB := by
  unfold center at h
  linarith


open Signs

/-- A positive functional on functions nonnegative above g. Only this
consequence of integration against the spectral measure is needed. -/
def PosOn (g : ℝ) (I : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, (∀ x, g ≤ x → 0 ≤ f x) → 0 ≤ I f

def poly (p : List ℤ) (m : ℤ) (g x : ℝ) : ℝ :=
  (m : ℝ) * ev p (x-g) 1

theorem integrated {g a : ℝ} {I : (ℝ → ℝ) → ℝ} {p : List ℤ} {m : ℤ}
    (h : PosOn g I) (hp : Good p) (hm : 0 ≤ m) (ha : a ≤ g) :
    0 ≤ I (poly p m a) := by
  apply h
  intro x hx
  exact mul_nonneg (by exact_mod_cast hm : (0:ℝ) ≤ m)
    (hp _ _ (sub_nonneg.mpr (ha.trans hx)) zero_le_one)

/-- Dot product of the holomorphic weights with the sequence of bracket norms. -/
def hol : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: p, H => a*H 0 + hol p (fun i => H (i+1))

def coeff : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: p, n+1 => coeff p n

theorem component (p : List ℤ) (H : ℕ → ℝ)
    (hp : ready p = true) (hn : ∀ i, 0 ≤ H i) (k : ℕ) :
    0 ≤ hol p H ∧ (coeff p k:ℝ)*H k ≤ hol p H := by
  induction p generalizing H k with
  | nil => simp [hol,coeff]
  | cons a p ih =>
    simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at hp
    have ha := mul_nonneg (by exact_mod_cast hp.1 : (0:ℝ) ≤ a) (hn 0)
    have sub := ih (fun i => H (i+1)) hp.2 (fun i => hn _) (k-1)
    rw [hol]
    refine ⟨add_nonneg ha sub.1,?_⟩
    cases k with
    | zero => exact le_add_of_nonneg_right sub.1
    | succ n => exact sub.2.trans (le_add_of_nonneg_left ha)

def IdentityAt (H : ℕ → ℝ) (I J : (ℝ → ℝ) → ℝ)
    (g : ℝ) (q t : List ℤ) (m n a : ℤ) (c : List ℤ) : Prop :=
  (a:ℝ) + I (poly q m g) + J (poly t n g) + hol c H = 0

theorem keep {H : ℕ → ℝ} {I J : (ℝ → ℝ) → ℝ} {g d : ℝ}
    {q t c : List ℤ} {m n a : ℤ}
    (hn : ∀ i, 0 ≤ H i) (hi : PosOn d I) (hj : PosOn d J)
    (he : IdentityAt H I J g q t m n a c)
    (hq : Good q) (ht : Good t) (hg : g ≤ d)
    (hm : 0 ≤ m) (hn' : 0 ≤ n) (hc : ready c = true)
    (k : ℕ) (target : ℝ) (pos : 0 < coeff c k)
    (margin : 0 < (a:ℝ) + (coeff c k:ℝ) * target) :
    Witness (H k) target := by
  have hp := integrated hi hq hm hg
  have hr := integrated hj ht hn' hg
  have hb := (component c H hc hn k).2
  unfold IdentityAt at he
  refine ⟨a, coeff c k, -((a:ℝ)+(coeff c k:ℝ)*H k), by exact_mod_cast pos, ?_, ?_, margin⟩
  · linarith
  · ring

/-- The two concrete integrated crossing identities, after clearing
positive denominators. Their derivation from the analytic crossing equations
and the external change of polynomial basis is an open hypothesis. -/
def Spectral (d h g f : ℝ) : Prop :=
  ∃ (H : ℕ → ℝ) (I J : (ℝ → ℝ) → ℝ),
    H 0 = h ∧ H 3 = (g/42)^2 ∧ H 5 = (f/2970)^2 ∧
    (∀ i, 0 ≤ H i) ∧ PosOn d I ∧ PosOn d J ∧
    IdentityAt H I J 3.83888 varianceQ varianceT varianceQmul varianceTmul
      varianceConst varianceC ∧
    IdentityAt H I J 3.838886 ballQ ballT ballQmul ballTmul ballConst ballC

theorem concrete {d h g f : ℝ} (hu : 3.838886 ≤ d) (hs : Spectral d h g f) :
    Witness h 0.66759 ∧ Witness ((g/42)^2) ((0.104/42)^2) ∧
    Witness ((f/2970)^2) ((7.82/2970)^2) := by
  obtain ⟨H,I,J,h₀,h₃,h₅,hn,hi,hj,w,v⟩ := hs
  have one := keep hn hi hj w varianceQ_sign varianceT_sign (by linarith)
    (by decide) (by decide) (by decide +kernel)
  have two := keep hn hi hj v ballQ_sign ballT_sign hu
    (by decide) (by decide) (by decide +kernel)
  rw [← h₀, ← h₃, ← h₅]
  refine ⟨one 0 _ (by decide) ?_,two 3 _ (by decide) ?_,two 5 _ (by decide) ?_⟩
  · norm_num [varianceConst, varianceC, coeff]
  · norm_num [ballConst, ballC, coeff]
  · norm_num [ballConst, ballC, coeff]

/-! ## Conditional assembly
X is intended to be the set of isometry classes. No type of hyperbolic
surfaces or spectral operator is defined here. Every bridge that remains
to be proved is a field of Inputs. -/

structure Inputs (X : Type*) (B : X) (gap : X → ℝ) where
  /-- Three quasimode families and data for the geometric heat estimate. -/
  heat : ThermalQuasimodes (gap B)
  /-- The designated eigenvalue is first in the positive spectrum. -/
  minGap : ∀ i, gap B ≤ heat.lam i
  /-- Spectral measures and certificate signs must provide these witnesses. -/
  H : X → ℝ
  third : X → ℝ
  fifth : X → ℝ
  spectral : ∀ u, 3.838886 ≤ gap u →
    Spectral (gap u) (H u) (third u) (fifth u)
  /-- Magnitudes in the largest-root chart and in the d = -1 chart. -/
  initial : X → Box
  normalized : X → Box
  charts : ∀ u, 3.838886 ≤ gap u → 6*H u-4 < 0.00554 →
    third u < 0.104 → fifth u < 7.82 →
    ChartEvidence (initial u) (normalized u) (third u) (fifth u) (6*H u-4)
  /-- A harmonic representative of size t. -/
  represents : X → ℝ → Prop
  atZero : ∀ u, represents u 0 → u = B
  /-- Period bounds, the Hodge operator model and the Torelli interpretation. -/
  periods : ∀ u, 3.838886 ≤ gap u → (normalized u).within 0.045 0.064 0.0135 →
    PeriodData (represents u)
  /-- A single set of integral and projection data serves all directions. -/
  coeffs : TrialCoefficients (gap B)
  /-- Decomposition, symmetry, energy, conformal and mass identities. -/
  trials : ∀ u t, represents u t → 0 < t → t ≤ 0.04 → TrialData coeffs (gap u) t

variable {X : Type*} {B : X} {gap : X → ℝ}

/-- A nonempty quasimode window supplies the upper endpoint needed
for the leading mass term in §6.5. -/
theorem Inputs.upperGap (h : Inputs X B gap) : gap B ≤ 3.838889 := by
  obtain ⟨a,ca,ma⟩ := h.heat.T.window (r:=0.0000005) h.heat.budget
    (by norm_num [center]) (by norm_num) (by norm_num [glueError,abs_div])
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < a.card by omega)
  have win := (abs_le.mp (ma i hi)).2
  unfold center at win
  linarith only [h.minGap i,win]

theorem Inputs.stability (h : Inputs X B gap) {u : X} {t : ℝ}
    (rep : h.represents u t) (pos : 0 < t) (upper : t ≤ 0.04) :
    gap u - gap B ≤ -0.03*t^2 := by
  exact local_drop pos.le upper ((h.trials u t rep pos upper).rayleigh pos upper
    (spectral_threshold h.heat.enclosure).le h.upperGap)

theorem localization (h : Inputs X B gap) (u : X) (hu : 3.838886 ≤ gap u) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 0.033 ∧ h.represents u t := by
  obtain ⟨w₀,w₃,w₅⟩ := concrete hu (h.spectral u hu)
  obtain ⟨hv,hg,hf⟩ := crossing w₀ w₃ w₅
  have box := (h.charts u hu hv hg hf).enclose hg hf hv
  exact (h.periods u hu box).cover

/-- Conditional global maximality and rigidity. -/
theorem conditional_maximizer (h : Inputs X B gap) (u : X) :
    gap u ≤ gap B ∧ (gap u = gap B ↔ u = B) := by
  have rigid (hc : gap B ≤ gap u) : u = B := by
    have high := le_trans (spectral_threshold h.heat.enclosure).le hc
    obtain ⟨t,ht,ht',rep⟩ := localization h u high
    rcases ht.eq_or_lt with zero | pos
    · exact h.atZero u (zero ▸ rep)
    · have upper : t ≤ 0.04 := by linarith
      have drop := h.stability rep pos upper
      have hp := mul_pos pos pos
      nlinarith
  refine ⟨?_,fun he => rigid he.ge, fun he => congrArg gap he⟩
  rcases le_total (gap u) (gap B) with smaller | larger
  · exact smaller
  · exact (congrArg gap (rigid larger)).le

end
end Bolza

#print axioms Bolza.vanishing
#print axioms Bolza.localization
#print axioms Bolza.local_drop
#print axioms Bolza.Inputs.stability
#print axioms Bolza.conditional_maximizer
