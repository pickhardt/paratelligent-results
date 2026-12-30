import EighteenFirst
import EighteenCorrectionPoint
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Replacement of the five deformation coefficients

The first variation has norm at most two on a bounded coefficient and
two square-integrable gradients. The mass pairings have norm at most
one. This file separates those operator estimates from the errors of
the actual normalizations and performs all five replacements. -/

namespace Bolza.First
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

/-- A normalized polynomial sample and its corrected field. -/
structure Sample (A : Type) [NormedAddCommGroup A] (R d : ℝ) where
  poly : A
  field : A
  old : ‖poly‖ ≤ R
  new : ‖field‖ ≤ R
  close : ‖field-poly‖ ≤ d

variable {A B G : Type} [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup G]

def Sample.val {R d : ℝ} (a : Sample A R d) (b : Bool) := if b then a.field else a.poly

/-- Additivity in each slot and an operator norm bound suffice. -/
structure Pairing (A B : Type) [NormedAddCommGroup A] [NormedAddCommGroup B] (K : ℝ) where
  apply : A →+ B →+ B →+ ℝ
  bound : ∀ a b c, |apply a b c| ≤ K * ‖a‖ * ‖b‖ * ‖c‖

theorem Pairing.change {K R S T u v w : ℝ} (p : Pairing A B K) (hk : 0 ≤ K)
    (a : Sample A R u) (b : Sample B S v) (c : Sample B T w) :
    |p.apply a.field b.field c.field - p.apply a.poly b.poly c.poly| ≤
      K*u*S*T + K*R*v*T + K*R*S*w := by
  have bnd (x : A) (y z : B) (r s t : ℝ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) (hz : ‖z‖ ≤ t) :
      |p.apply x y z| ≤ K*r*s*t :=
    (p.bound x y z).trans
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hx hk) hy (norm_nonneg _)
        (mul_nonneg hk ((norm_nonneg _).trans hx))) hz (norm_nonneg _)
        (mul_nonneg (mul_nonneg hk ((norm_nonneg _).trans hx)) ((norm_nonneg _).trans hy)))
  have h₁ := bnd _ _ _ _ _ _ a.close b.new c.new
  have h₂ := bnd _ _ _ _ _ _ a.old b.close c.new
  have h₃ := bnd _ _ _ _ _ _ a.old b.old c.close
  simp only [map_sub,AddMonoidHom.sub_apply] at h₁ h₂ h₃
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃]

theorem Sample.square {d : ℝ} (a : Sample A 3 d) :
    ‖a.field‖^2 - ‖a.poly‖^2 ≤ 6*d := by
  have s := (abs_le.mp ((abs_norm_sub_norm_le a.field a.poly).trans a.close)).2
  have ds := (norm_nonneg _).trans a.close
  have b : ‖a.field‖+‖a.poly‖ ≤ 6 := by linarith only [a.old,a.new]
  have c : 0 ≤ ‖a.field‖+‖a.poly‖ := by positivity
  linarith only [mul_le_mul s b c ds]

/-- Sup norms are used for the weights. The two other spaces represent
fields and gradients in their respective L² norms. -/
structure Fields (A B G : Type) [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (r : TrialIntegrals) (d : ProjectionLoss r.q) where
  V : Pairing A G 2
  weighted : Pairing A G 1
  mass : Pairing A B 1
  g : Fin 3 → Sample G 2 d.f
  f : Fin 3 → Sample B 1 d.f
  h : Fin 2 → Sample G 3 d.e
  orthogonal : ∀ (b : Bool) (x y : ℝ), ‖x • (h 0).val b + y • (h 1).val b‖^2 =
    x^2 * ‖(h 0).val b‖^2 + y^2 * ‖(h 1).val b‖^2
  plus : Fin 3 → Sample A 0.535 d.q
  minus : Fin 3 → Sample A 0.535 d.q
  density : Sample A 0.096 d.m

namespace Fields
variable [NormedSpace ℝ G]
variable {r : TrialIntegrals} {d : ProjectionLoss r.q} (p : Fields A B G r d)

def signed (b : Bool) :=
  let q := fun i => (p.plus i).val b
  let f := fun i => (p.g i).val b
  (p.V.apply (q 2) (f 0) (f 1) + p.V.apply (q 0) (f 1) (f 2) -
   p.V.apply (q 1) (f 2) (f 0))/3

def energy (b : Bool) :=
  let g := fun i => (p.g i).val b
  let t := fun i => p.weighted.apply (p.density.val b) (g i) (g i)
  2*(t 0 + t 1 + t 2)/3

def scalar (b : Bool) :=
  let f := fun i => (p.f i).val b
  let t := fun i => p.mass.apply (p.density.val b) (f i) (f i)
  (t 0 + t 1 + t 2)/3

/-- The two coefficients in each row have Euclidean norm one.
Take the norm of their combination before estimating the pairing. -/
def mix (p : Fields A B G r d) (x y : ℝ) (hxy : x^2+y^2 = 1) : Sample G 3 (2*d.e) := by
  have size (b : Bool) (i : Fin 2) : ‖(p.h i).val b‖^2 ≤ 3^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    cases b
    · exact (p.h i).old
    · exact (p.h i).new
  have est (b : Bool) : ‖x • (p.h 0).val b + y • (p.h 1).val b‖ ≤ 3 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [p.orthogonal]
    linarith only [hxy,mul_le_mul_of_nonneg_left (size b 0) (sq_nonneg x),
      mul_le_mul_of_nonneg_left (size b 1) (sq_nonneg y)]
  refine ⟨x • (p.h 0).poly + y • (p.h 1).poly,
    x • (p.h 0).field + y • (p.h 1).field,est false,est true,?_⟩
  have step (z : ℝ) (i : Fin 2) (h : z^2 ≤ 1) :
      ‖z • ((p.h i).field - (p.h i).poly)‖ ≤ d.e := by
    rw [norm_smul,Real.norm_eq_abs]
    have a : |z| ≤ 1 := by
      simpa only [abs_one] using (sq_le_sq.mp (show z^2 ≤ (1:ℝ)^2 by simpa using h))
    exact (mul_le_of_le_one_left (norm_nonneg _) a).trans (p.h i).close
  rw [add_sub_add_comm,← smul_sub,← smul_sub,two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (step x 0 (by linarith only [hxy,sq_nonneg y]))
    (step y 1 (by linarith only [hxy,sq_nonneg x])))

private theorem unitL : (-Real.sqrt 3/2)^2 + (-(1:ℝ)/2)^2 = 1 := by
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

private theorem unitR : (-Real.sqrt 3/2)^2 + ((1:ℝ)/2)^2 = 1 := by
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

def coupling (b : Bool) :=
  let a := fun i (u : Sample G 3 (2*d.e)) =>
    p.V.apply ((p.minus i).val b) ((p.g i).val b) (u.val b)
  a 0 (p.mix _ _ unitL) + a 1 (p.mix _ _ unitR) + a 2 (p.mix 0 1 (by norm_num))

def pairEnergy (b : Bool) := (‖(p.h 0).val b‖^2 + ‖(p.h 1).val b‖^2)/2

theorem signed_change :
    p.signed false - 8*d.q - 8*0.535*d.f ≤ p.signed true := by
  have h (i j k) := abs_le.mp (p.V.change (by norm_num) (p.plus i) (p.g j) (p.g k))
  simp only [signed,Sample.val,if_true,Bool.false_eq_true,if_false]
  linarith only [h 2 0 1,h 0 1 2,h 1 2 0]

theorem energy_change : p.energy true ≤ p.energy false + 8*d.m + 8*0.096*d.f := by
  have h (i) := (abs_le.mp (p.weighted.change (by norm_num) p.density (p.g i) (p.g i))).2
  simp only [energy,Sample.val,if_true,Bool.false_eq_true,if_false]
  linarith only [h 0,h 1,h 2]

theorem scalar_change : p.scalar true ≤ p.scalar false + d.m + 2*0.096*d.f := by
  have h (i) := (abs_le.mp (p.mass.change (by norm_num) p.density (p.f i) (p.f i))).2
  simp only [scalar,Sample.val,if_true,Bool.false_eq_true,if_false]
  linarith only [h 0,h 1,h 2]

theorem pairEnergy_change : p.pairEnergy true ≤ p.pairEnergy false + 6*d.e := by
  simp only [pairEnergy,Sample.val,if_true,Bool.false_eq_true,if_false]
  linarith only [(p.h 0).square,(p.h 1).square]

theorem coupling_change :
    p.coupling false - 6*(6*d.q + 3*0.535*d.f + 4*0.535*d.e) ≤ p.coupling true := by
  have h (i) (u : Sample G 3 (2*d.e)) :=
    (abs_le.mp (p.V.change (by norm_num) (p.minus i) (p.g i) u)).1
  simp only [coupling,Sample.val,if_true,Bool.false_eq_true,if_false]
  linarith only [h 0 (p.mix _ _ unitL),h 1 (p.mix _ _ unitR),h 2 (p.mix 0 1 (by norm_num))]

/-- The five equations concern the polynomial samples on the tiles,
before any projection, normalization error, or gluing. -/
structure Tiles : Prop where
  signed : p.signed false = r.I₆/(3*r.q*r.f^2)
  energy : p.energy false = r.I₇/(r.q^2*r.f^2)
  scalar : p.scalar false = r.I₈/(r.q^2*r.f^2)
  coupling : p.coupling false = r.I₉/(r.q*r.f*r.h)
  pairEnergy : p.pairEnergy false = r.I₄/(2*r.h^2)

def coefficients {lam : ℝ} (tiles : p.Tiles) (hl : 0 ≤ lam) : TrialCoefficients lam where
  raw := r
  loss := d
  c₁ := p.signed true
  T := p.energy true
  W := lam*(p.scalar true - 1/(4*Real.pi))
  β := p.coupling true
  A := (p.pairEnergy true - lam)/3
  compression := by rw [← tiles.signed]; exact p.signed_change
  weighted := by rw [← tiles.energy]; exact p.energy_change
  center := by
    rw [← tiles.scalar]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right p.scalar_change _) hl
  coupling := by rw [← tiles.coupling]; exact p.coupling_change
  energy := by rw [← tiles.pairEnergy]; linarith only [p.pairEnergy_change]

#print axioms coefficients
end Fields
end
end Bolza.First

/-! # The first compression from the same samples as the five coefficients

The matrix entries below use the corrected fields. The polynomial
integrals enter solely through the separate comparison of the samples. -/

namespace Bolza.First.Fields
noncomputable section
set_option maxHeartbeats 2500000

variable {A B G : Type} [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {r : TrialIntegrals} {d : ProjectionLoss r.q} (p : Fields A B G r d)

def axis (a : A) : Quad :=
  let v := fun i j => p.V.apply a (p.g i).field (p.g j).field
  ⟨v 0 0,v 1 1,v 2 2,v 1 2,v 2 0,v 0 1⟩

def component (h : Fin 3 → Sample A 0.535 d.q) : Triple :=
  ⟨p.axis (h 0).field,p.axis (h 1).field,p.axis (h 2).field⟩

def compression (even : (p.component p.plus).Even)
    (odd : (p.component p.minus).Odd) : Compression (p.signed true) where
  plus := p.component p.plus
  minus := p.component p.minus
  even := even
  odd := odd
  coeff := by
    simp only [component,axis,signed,Sample.val,if_true]
    ring

theorem first {lam x t target : ℝ} (tiles : p.Tiles) (hl : 0 ≤ lam)
    (even : (p.component p.plus).Even) (odd : (p.component p.minus).Odd)
    (v w : Bolza.First.V) (hx : x^2 = sq v) (ht : t ≤ 0.04)
    (trial : ∀ u : Bolza.First.V, sq u = 1 → ∃ f : TrialForm target t 1,
      (f.E-lam-(p.compression even odd).eval v w u)*(1-0.535*t) ≤ 2*0.287*lam*t^2) :
    Nonempty (FirstTrial target lam t x (p.coefficients tiles hl).c₁) :=
  (p.compression even odd).first v w hx ht trial

#print axioms compression
#print axioms first
end
end Bolza.First.Fields

/-! # Operator norm of the first variation and the weighted mass pairing

The same argument applies to globally defined fields and to the
piecewise gradients of the tile samples. It uses only their L² norms
and the sup bound for the multiplier. -/

namespace Bolza.First
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]

structure SamplesOn (μ : Measure X) (A B : Type) [NormedAddCommGroup A]
    [NormedAddCommGroup B] where
  weight : A → X → ℂ
  field : B → X → ℂ
  sup : ∀ a x, ‖weight a x‖ ≤ ‖a‖
  square : ∀ b, Integrable (fun x => ‖field b x‖^2) μ
  mass : ∀ b, ∫ x, ‖field b x‖^2 ∂μ = ‖b‖^2

namespace SamplesOn
variable (s : SamplesOn μ A B)

/-- Integrated Cauchy bound after multiplying by twice the product of
the two L² norms. This form avoids division by a possibly zero norm. -/
theorem bound {K : ℝ} (b c : B) (hb : 0 < ‖b‖) (hc : 0 < ‖c‖)
    (hk : 0 ≤ K) {g : X → ℝ} (hg : Integrable g μ)
    (h : ∀ x, |g x| ≤ K * ‖s.field b x‖ * ‖s.field c x‖) :
    |∫ x, g x ∂μ| ≤ K*‖b‖*‖c‖ := by
  have hi := integral_mono (hg.abs.const_mul (2*‖b‖*‖c‖))
    (((s.square b).const_mul (K*‖c‖^2)).add ((s.square c).const_mul (K*‖b‖^2)))
    (by
      intro x
      change 2*‖b‖*‖c‖ * |g x| ≤
        K*‖c‖^2 * ‖s.field b x‖^2 + K*‖b‖^2 * ‖s.field c x‖^2
      linarith only [mul_le_mul_of_nonneg_left (h x) (show 0 ≤ 2*‖b‖*‖c‖ by positivity),
        mul_nonneg hk (sq_nonneg (‖c‖ * ‖s.field b x‖ - ‖b‖ * ‖s.field c x‖))])
  change (∫ x, 2*‖b‖*‖c‖ * |g x| ∂μ) ≤
    (∫ x, K*‖c‖^2 * ‖s.field b x‖^2 + K*‖b‖^2 * ‖s.field c x‖^2 ∂μ) at hi
  rw [integral_const_mul,integral_add ((s.square b).const_mul (K*‖c‖^2))
    ((s.square c).const_mul (K*‖b‖^2)),integral_const_mul,integral_const_mul,s.mass,s.mass] at hi
  have a : |∫ x, g x ∂μ| ≤ ∫ x, |g x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) g
  refine a.trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 2*‖b‖*‖c‖ by positivity)
  linarith only [hi]

def ofKernel {K : ℝ} (hk : 0 ≤ K) (k : ℂ → ℂ → ℂ → ℝ)
    (cost : ∀ z u v, |k z u v| ≤ K*‖z‖*‖u‖*‖v‖)
    (L : A →+ B →+ B →+ ℝ)
    (int : ∀ a b c, Integrable (fun x => k (s.weight a x) (s.field b x) (s.field c x)) μ)
    (eq : ∀ a b c, L a b c = ∫ x, k (s.weight a x) (s.field b x) (s.field c x) ∂μ) :
    Pairing A B K where
  apply := L
  bound := by
    intro a b c
    by_cases hb : b = 0
    · simp [hb]
    by_cases hc : c = 0
    · simp [hc]
    rw [eq]
    apply s.bound b c (norm_pos_iff.mpr hb) (norm_pos_iff.mpr hc)
      (mul_nonneg hk (norm_nonneg a)) (int a b c)
    intro x
    exact (cost _ _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (s.sup a x) hk) (norm_nonneg _)) (norm_nonneg _))

def weighted (z u v : ℂ) := (z * u * conj v).re

theorem weight_bound (z u v : ℂ) : |weighted z u v| ≤ 1*‖z‖*‖u‖*‖v‖ := by
  simpa only [weighted,norm_mul,Complex.norm_conj,one_mul] using
    Complex.abs_re_le_norm (z*u*conj v)

abbrev variation := s.ofKernel (show (0:ℝ) ≤ 2 by norm_num) Correct.V Correct.V_abs
abbrev density := s.ofKernel (show (0:ℝ) ≤ 1 by norm_num) weighted weight_bound

#print axioms bound
#print axioms variation
#print axioms density
end SamplesOn
end
end Bolza.First
