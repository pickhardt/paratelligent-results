import NTrace
import NRotate
import NTurn

/-! # The deformation fields from two weak equations
The pointwise pairings, both ellipticity bounds, the five integral identities
the maximum principle and all integrability statements of `HarmonicFields` are proved here. The data
are the Beltrami coefficient m of the harmonic frame, the conformal factor v and
the potential Z with their gradients, and one weak equation for each of v, Z. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Finset Set Klein.Stability.Symmetry
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000

/-- Inner product of two gradients in the reference frame. -/
def inner₀ (a b : ℂ) : ℝ := (a*conj b).re

/-- The Dirichlet pairing of two gradients for the metric |ω + m ω̄|²,
with its area element, in the reference frame. -/
def pairing (m a b : ℂ) : ℝ :=
  ((1+‖m‖^2)*inner₀ a b - 2*(conj m*a*b).re)/(1-‖m‖^2)

theorem inner_self (a : ℂ) : inner₀ a a = ‖a‖^2 := by
  rw [inner₀,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem inner_abs (a b : ℂ) : |inner₀ a b| ≤ ‖a‖*‖b‖ := by
  simpa [inner₀] using Complex.abs_re_le_norm (a*conj b)

theorem cubic_abs (m a b : ℂ) : |(conj m*a*b).re| ≤ ‖m‖*(‖a‖*‖b‖) := by
  simpa [mul_assoc] using Complex.abs_re_le_norm (conj m*a*b)

/-- The smallest eigenvalue of the pairing is (1-|m|)/(1+|m|). -/
theorem pairing_lower {m : ℂ} (hm : ‖m‖ < 1) (a : ℂ) :
    (1-‖m‖)*‖a‖^2 ≤ (1+‖m‖)*pairing m a a := by
  have r := norm_nonneg m
  have d : 0 < 1-‖m‖^2 := by nlinarith only [hm,r]
  have c := (abs_le.mp (cubic_abs m a a)).2
  rw [pairing,inner_self,mul_div_assoc',le_div_iff₀ d]
  have p := mul_le_mul_of_nonneg_left c (show 0 ≤ 2*(1+‖m‖) by positivity)
  linear_combination p

/-- The pairing differs from the reference one by at most 2|m|/(1-|m|). -/
theorem pairing_distortion {m : ℂ} (hm : ‖m‖ < 1) (a b : ℂ) :
    (1-‖m‖)^2*(inner₀ a b-pairing m a b)^2 ≤ 4*‖a‖^2*(‖m‖^2*‖b‖^2) := by
  have r := norm_nonneg m
  have d : 0 < 1-‖m‖^2 := by nlinarith only [hm,r]
  have p : 0 < 1+‖m‖ := by linarith
  have e : (1+‖m‖)*((1-‖m‖)*(inner₀ a b-pairing m a b)) =
      2*((conj m*a*b).re-‖m‖^2*inner₀ a b) := by
    rw [pairing]; field_simp; ring
  have c : |(1+‖m‖)*((1-‖m‖)*(inner₀ a b-pairing m a b))| ≤ (1+‖m‖)*(2*(‖m‖*(‖a‖*‖b‖))) := by
    rw [e,abs_mul,abs_two]
    have t := abs_sub ((conj m*a*b).re) (‖m‖^2*inner₀ a b)
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖m‖)] at t
    have i := mul_le_mul_of_nonneg_left (inner_abs a b) (sq_nonneg ‖m‖)
    linear_combination 2*t+2*cubic_abs m a b+2*i
  rw [abs_mul,abs_of_pos p] at c
  have s := pow_le_pow_left₀ (abs_nonneg _) (le_of_mul_le_mul_left c p) 2
  rw [sq_abs] at s
  linear_combination s

/-- A weak maximum principle. If q has nonnegative integral against every
truncation (c-v)⁺, then q is nonnegative at some minimum point of v. -/
theorem minimum_sign {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {v q : Ω → ℝ} (cv : Continuous v) (cq : Continuous q)
    (h : ∀ c, 0 ≤ ∫ p, q p * max (c-v p) 0 ∂μ) : ∃ p, (∀ x, v p ≤ v x) ∧ 0 ≤ q p := by
  obtain ⟨o,_,ho⟩ := isCompact_univ.exists_isMinOn univ_nonempty cv.continuousOn
  have ho : ∀ x, v o ≤ v x := fun x => ho (mem_univ x)
  by_contra! no
  -- below some level above the minimum, q is negative
  obtain ⟨c,hc,neg⟩ : ∃ c, v o < c ∧ ∀ x, v x < c → q x < 0 := by
    let K := {x | 0 ≤ q x}
    have kc : IsCompact K := (isClosed_le continuous_const cq).isCompact
    rcases K.eq_empty_or_nonempty with e|ne
    · refine ⟨v o+1,by linarith,fun x _ => ?_⟩
      by_contra! k
      exact (e ▸ k : x ∈ (∅:Set Ω)).elim
    · obtain ⟨k,hk,mk⟩ := kc.exists_isMinOn ne cv.continuousOn
      refine ⟨v k,lt_of_le_of_ne (ho k) fun e => ?_,fun x hx => ?_⟩
      · exact (no k fun x => e ▸ ho x).not_le hk
      · by_contra! l
        exact (mk (show x ∈ K from l)).not_lt hx
  have pos : 0 < ∫ p, -(q p * max (c-v p) 0) ∂μ := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := o) (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
    · intro x
      change 0 ≤ -(q x * max (c-v x) 0)
      rcases lt_or_ge (v x) c with l|l
      · rw [←neg_mul]; exact mul_nonneg (neg_nonneg.mpr (neg x l).le) (le_max_right _ _)
      · rw [max_eq_right (by linarith),mul_zero,neg_zero]
    · rw [max_eq_left (by linarith)]
      exact neg_ne_zero.mpr (mul_ne_zero (neg o hc).ne (by linarith))
  rw [integral_neg] at pos
  linarith only [pos,h c]

theorem pairing_nonneg {m : ℂ} (hm : ‖m‖ < 1) (a : ℂ) : 0 ≤ pairing m a a := by
  have h := pairing_lower hm a
  have k : 0 ≤ (1-‖m‖)*‖a‖^2 := mul_nonneg (by linarith) (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right (k.trans h) (by linarith [norm_nonneg m])

theorem pairing_neg (m a : ℂ) : pairing m a (-a) = -pairing m a a := by
  simp only [pairing,inner₀,map_neg,mul_neg,Complex.neg_re]; ring

/-- The 168 translates of a harmonic parameter. -/
def turns {t : ℝ} (seed : SixVector) (h : sqSize seed = t^2) : Orbit t := (Rotation.action seed h).orbit

/-- The analytic data of one deformation. `Test f df` means that f is an
admissible test function with gradient df. -/
structure WeakFields (t L : ℝ) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [point₀ : Nonempty Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  μ : Measure Ω
  [finite : IsFiniteMeasure μ]
  [full : μ.IsOpenPosMeasure]
  lifts : ℕ → Lift L μ
  covering : ∀ i ∈ range 21, Continuous (lifts i).proj
  ht : 0 ≤ t
  hu : t ≤ 0.14
  origin : Box.Point
  reference : Box.Reference L origin
  /-- The harmonic frame. The Beltrami coefficient is its value on the zeroth column. -/
  seed : SixVector
  seed_norm : sqSize seed = t^2
  row : Ω → SixVector
  localChart : ∀ p x, Stability.Centered (evaluate (row p) x) (√(sqSize x))
  mass : (∫ p, ‖evaluate (row p) ((turns seed seed_norm).col 0)‖^2 ∂μ) = t^2
  form : ∀ i ∈ range 21, Quadratic (lifts i) (fun p => ‖evaluate (row p) ((turns seed seed_norm).col 0)‖^2)
  v : Ω → ℝ
  dv : Ω → ℂ
  Z : Ω → ℝ
  dZ : Ω → ℂ
  continuous : Continuous v ∧ Continuous Z ∧ Continuous (fun p => ‖evaluate (row p) ((turns seed seed_norm).col 0)‖^2)
  measurable : AEStronglyMeasurable (fun p => evaluate (row p) ((turns seed seed_norm).col 0)) μ ∧
    AEStronglyMeasurable dv μ
  bounded : ∃ C, ∀ p, ‖dv p‖ ≤ C ∧ ‖dZ p‖ ≤ C
  Test : (Ω → ℝ) → (Ω → ℂ) → Prop
  test_one : Test (fun _ => 1) (fun _ => 0)
  test_v : Test v dv
  test_Z : Test Z dZ
  /-- Truncations of v are admissible, with the truncated gradient. -/
  test_below : ∀ c, Test (fun p => max (c-v p) 0) (fun p => if v p < c then -dv p else 0)
  test_above : ∀ c, Test (fun p => max (v p-c) 0) (fun p => if c < v p then dv p else 0)
  /-- The negative part of Z is admissible. -/
  test_neg : Test (fun p => max (-Z p) 0) (fun p => if Z p < 0 then -dZ p else 0)
  /-- The curvature equation for the conformal factor. -/
  curvature : ∀ f df, Test f df →
    (∫ p, pairing (evaluate (row p) ((turns seed seed_norm).col 0)) (dv p) (df p) ∂μ) +
      (∫ p, reaction (‖evaluate (row p) ((turns seed seed_norm).col 0)‖^2) (v p) * f p ∂μ) = 0
  /-- The potential of the 21 curves: (2-Δ)Z is their arclength measure. -/
  potential : ∀ f df, Test f df →
    (∑ i ∈ range 21, (∫ s, f ((lifts i).proj (point s 0)) ∂arc L)) =
      (∫ p, inner₀ (df p) (dZ p) ∂μ) + 2*(∫ p, f p * Z p ∂μ)
  measurable_dZ : Measurable dZ
  /-- One-sided derivatives of Z on the two sides of each curve. -/
  right : ∀ i ∈ range 21, Slope (lifts i) Z dZ 1
  left : ∀ i ∈ range 21, Slope (lifts i) Z dZ (-1)
  /-- The rotations of the Klein quartic, as maps of the surface. -/
  motion : Fin 168 → Ω → Ω
  motion_measure : ∀ g, MeasurePreserving (motion g) μ μ
  motion_frame : ∀ g p, ‖evaluate (row (motion g p)) ((turns seed seed_norm).col 0)‖ =
    ‖evaluate (row p) ((turns seed seed_norm).col g)‖
  motion_Z : ∀ g p, Z (motion g p) = Z p
  motion_dZ : ∀ g, ∀ᵐ p ∂μ, ‖dZ (motion g p)‖ = ‖dZ p‖
  /-- They permute the 21 curves, by a shift or a reversal of the parameter. -/
  perm : Fin 168 → Equiv.Perm (Fin 21)
  side : Fin 168 → Fin 21 → ℝ
  side_unit : ∀ g i, side g i = 1 ∨ side g i = -1
  shift : Fin 168 → Fin 21 → ℝ
  motion_curve : ∀ g (i : Fin 21) s, motion g ((lifts i).proj (point s 0)) =
    (lifts (perm g i)).proj (point (side g i*s+shift g i) 0)

attribute [instance] WeakFields.top WeakFields.compact WeakFields.point₀ WeakFields.meas
  WeakFields.borel WeakFields.finite WeakFields.full

namespace WeakFields
variable {t L : ℝ} (a : WeakFields t L)

abbrev orbit : Orbit t := turns a.seed a.seed_norm

def m (p : a.Ω) : ℂ := evaluate (a.row p) (a.orbit.col 0)

theorem small (p : a.Ω) : ‖a.m p‖ ≤ 1/2 := by
  have k := (a.localChart p (a.orbit.col 0)).bound (sqrt_nonneg _)
  rw [a.orbit.unitary,sqrt_sq a.ht] at k
  exact k.trans (by linarith only [a.hu])

/-- Every continuous expression in the data is integrable. -/
theorem integrable {F : ℂ × ℝ × ℂ × ℝ × ℂ → ℝ} (c : Continuous F) :
    Integrable (fun p => F (a.m p,a.v p,a.dv p,a.Z p,a.dZ p)) a.μ := by
  obtain ⟨C₀,b₀⟩ := a.bounded
  obtain ⟨m₁,m₃⟩ := a.measurable
  have m₅ := a.measurable_dZ.aestronglyMeasurable (μ := a.μ)
  have m₂ := a.continuous.1.aestronglyMeasurable (μ := a.μ)
  have m₄ := a.continuous.2.1.aestronglyMeasurable (μ := a.μ)
  obtain ⟨V,hV⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuous.1.continuousOn
  obtain ⟨W,hW⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuous.2.1.continuousOn
  let C := max C₀ (max V W)
  have b (p : a.Ω) : |a.v p| ≤ C ∧ ‖a.dv p‖ ≤ C ∧ |a.Z p| ≤ C ∧ ‖a.dZ p‖ ≤ C :=
    ⟨(hV p (mem_univ p)).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (b₀ p).1.trans (le_max_left _ _),
      (hW p (mem_univ p)).trans ((le_max_right _ _).trans (le_max_right _ _)),
      (b₀ p).2.trans (le_max_left _ _)⟩
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ × ℝ × ℂ × ℝ × ℂ) (max C (1/2))).exists_bound_of_continuousOn
    c.continuousOn
  refine (integrable_const B).mono' (c.comp_aestronglyMeasurable
    (m₁.prodMk (m₂.prodMk (m₃.prodMk (m₄.prodMk m₅))))) (Filter.Eventually.of_forall fun p => ?_)
  apply hB
  obtain ⟨h₁,h₂,h₃,h₄⟩ := b p
  rw [mem_closedBall_zero_iff]
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  exact ⟨(a.small p).trans (le_max_right _ _),h₁.trans (le_max_left _ _),
    h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),h₄.trans (le_max_left _ _)⟩

theorem inner_continuous {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => inner₀ (f x) (g x)) :=
  Complex.continuous_re.comp (hf.mul (Complex.continuous_conj.comp hg))

theorem integrable_pairing {f : ℂ × ℝ × ℂ × ℝ × ℂ → ℂ} (hf : Continuous f) :
    Integrable (fun p => pairing (a.m p) (a.dv p) (f (a.m p,a.v p,a.dv p,a.Z p,a.dZ p))) a.μ := by
  have den (x : ℂ × ℝ × ℂ × ℝ × ℂ) : max (1-‖x.1‖^2) (1/2) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
  have c : Continuous (fun x : ℂ × ℝ × ℂ × ℝ × ℂ =>
      ((1+‖x.1‖^2)*inner₀ x.2.2.1 (f x) - 2*(conj x.1*x.2.2.1*f x).re)/max (1-‖x.1‖^2) (1/2)) := by
    refine Continuous.div ?_ (by fun_prop) den
    refine ((by fun_prop : Continuous fun x : ℂ × ℝ × ℂ × ℝ × ℂ => 1+‖x.1‖^2).mul
      (inner_continuous (by fun_prop) hf)).sub (continuous_const.mul (Complex.continuous_re.comp ?_))
    exact ((Complex.continuous_conj.comp continuous_fst).mul (by fun_prop)).mul hf
  refine (a.integrable c).congr (Filter.Eventually.of_forall fun p => ?_)
  have s := a.small p
  have k : (1:ℝ)/2 ≤ 1-‖a.m p‖^2 := by nlinarith only [s,norm_nonneg (a.m p)]
  simp only [pairing,max_eq_left k]

def q (p : a.Ω) : ℝ := reaction (‖a.m p‖^2) (a.v p)
theorem q_continuous : Continuous a.q := by
  have c := a.continuous.2.2
  have d := a.continuous.1
  change Continuous (fun p => (1-‖evaluate (a.row p) (a.orbit.col 0)‖^2)*exp (2*a.v p)-1)
  fun_prop

theorem lower : ∃ p, (∀ x, a.v p ≤ a.v x) ∧ 0 ≤ a.q p := by
  apply minimum_sign (μ := a.μ) a.continuous.1 a.q_continuous
  intro c
  have h := a.curvature _ _ (a.test_below c)
  have n : (∫ p, pairing (a.m p) (a.dv p) (if a.v p < c then -a.dv p else 0) ∂a.μ) ≤ 0 := by
    apply integral_nonpos
    intro p
    change pairing (a.m p) (a.dv p) (if a.v p < c then -a.dv p else 0) ≤ 0
    split
    · rw [pairing_neg]
      exact neg_nonpos.mpr (pairing_nonneg ((a.small p).trans_lt (by norm_num)) _)
    · simp [pairing,inner₀]
  change _ + (∫ p, a.q p * max (c-a.v p) 0 ∂a.μ) = 0 at h
  change (∫ p, pairing (a.m p) (a.dv p) (if a.v p < c then -a.dv p else 0) ∂a.μ) + _ = 0 at h
  linarith only [h,n]

theorem upper : ∃ p, (∀ x, a.v x ≤ a.v p) ∧ a.q p ≤ 0 := by
  obtain ⟨p,h,k⟩ := minimum_sign (μ := a.μ) a.continuous.1.neg a.q_continuous.neg (by
    intro c
    have h := a.curvature _ _ (a.test_above (-c))
    have n : 0 ≤ (∫ p, pairing (a.m p) (a.dv p) (if -c < a.v p then a.dv p else 0) ∂a.μ) := by
      apply integral_nonneg
      intro p
      change 0 ≤ pairing (a.m p) (a.dv p) (if -c < a.v p then a.dv p else 0)
      split
      · exact pairing_nonneg ((a.small p).trans_lt (by norm_num)) _
      · simp [pairing,inner₀]
    change (∫ p, pairing (a.m p) (a.dv p) (if -c < a.v p then a.dv p else 0) ∂a.μ) +
      (∫ p, a.q p * max (a.v p- -c) 0 ∂a.μ) = 0 at h
    have e : (∫ p, -a.q p * max (c- -a.v p) 0 ∂a.μ) = -(∫ p, a.q p * max (a.v p- -c) 0 ∂a.μ) := by
      rw [←integral_neg]
      congr 1; funext p
      rw [show c- -a.v p = a.v p- -c by ring,neg_mul]
    change 0 ≤ ∫ p, -a.q p * max (c- -a.v p) 0 ∂a.μ
    rw [e]; linarith only [h,n])
  exact ⟨p,fun x => neg_le_neg_iff.mp (h x),neg_nonneg.mp k⟩

theorem point_continuous : Continuous (fun s : ℝ => point s 0) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have e : ((↑) : UpperHalfPlane → ℂ) ∘ (fun s : ℝ => point s 0) =
      fun s : ℝ => Complex.I*Complex.exp (conj (s+Strip.Holomorphic.height 0*Complex.I)) :=
    funext fun s => point_flat s 0
  rw [e]
  exact continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_conj.comp (by fun_prop)))

/-- The potential is nonnegative: test its equation with its negative part. -/
theorem Zpos (p : a.Ω) : 0 ≤ a.Z p := by
  have h := a.potential _ _ a.test_neg
  have l : 0 ≤ ∑ i ∈ range 21, (∫ s, max (-a.Z ((a.lifts i).proj (point s 0))) 0 ∂arc L) :=
    sum_nonneg fun i _ => integral_nonneg fun s => le_max_right _ _
  have n : (∫ p, inner₀ (if a.Z p < 0 then -a.dZ p else 0) (a.dZ p) ∂a.μ) ≤ 0 := by
    apply integral_nonpos
    intro p
    change inner₀ (if a.Z p < 0 then -a.dZ p else 0) (a.dZ p) ≤ 0
    split
    · have e : inner₀ (-a.dZ p) (a.dZ p) = -‖a.dZ p‖^2 := by
        rw [←inner_self]; simp only [inner₀,neg_mul,Complex.neg_re]
      rw [e]; exact neg_nonpos.mpr (sq_nonneg _)
    · simp [inner₀]
  have cZ := a.continuous.2.1
  by_contra! k
  have pos : 0 < ∫ p, -(max (-a.Z p) 0 * a.Z p) ∂a.μ := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := p) (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
    · intro x
      change 0 ≤ -(max (-a.Z x) 0 * a.Z x)
      rcases le_total (a.Z x) 0 with l|l
      · rw [←mul_neg]; exact mul_nonneg (le_max_right _ _) (neg_nonneg.mpr l)
      · rw [max_eq_right (by linarith),zero_mul,neg_zero]
    · rw [max_eq_left (by linarith)]
      exact neg_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr k.ne) k.ne)
  rw [integral_neg] at pos
  linarith only [h,l,n,pos]

theorem transport {w : a.Ω → ℝ} (iw : Integrable (fun p => ‖a.m p‖^2*w p) a.μ)
    (hw : ∀ g, ∀ᵐ p ∂a.μ, w (a.motion g p) = w p) :
    a.orbit.Integrals a.μ a.row (fun p => ‖a.m p‖^2) w := by
  intro g
  have k := a.motion_measure g
  have e : (fun p => ‖a.m (a.motion g p)‖^2*w (a.motion g p)) =ᵐ[a.μ]
      fun p => a.orbit.translate a.row g p*w p := by
    filter_upwards [hw g] with p hp
    rw [hp,m,a.motion_frame]; rfl
  constructor
  · exact ((k.integrable_comp iw.aestronglyMeasurable).mpr iw).congr e
  · rw [←integral_congr_ae e]
    have i := integral_map (μ := a.μ) k.measurable.aemeasurable
      (f := fun p => ‖a.m p‖^2*w p) (by rw [k.map_eq]; exact iw.aestronglyMeasurable)
    rw [k.map_eq] at i
    exact i.symm

def toHarmonic : HarmonicFields t L where
  Ω := a.Ω
  μ := a.μ
  lifts := a.lifts
  v := a.v
  Z := a.Z
  e p := ‖a.m p‖^2
  g p := ‖a.dv p‖
  h p := ‖a.dZ p‖
  U p := pairing (a.m p) (a.dv p) (a.dv p)
  A p := pairing (a.m p) (a.dv p) (a.dZ p)
  D p := inner₀ (a.dv p) (a.dZ p)
  ht := a.ht
  hu := a.hu
  origin := a.origin
  reference := a.reference
  along i hi := (a.continuous.1.comp ((a.covering i hi).comp point_continuous)).continuousOn
  orbit := a.orbit
  row := a.row
  base _ := rfl
  localChart := a.localChart
  mass := a.mass
  lower := a.lower
  upper := a.upper
  elliptic p := by
    rw [sqrt_sq (norm_nonneg _)]
    exact pairing_lower ((a.small p).trans_lt (by norm_num)) _
  distortion p := by
    rw [sqrt_sq (norm_nonneg _)]
    exact pairing_distortion ((a.small p).trans_lt (by norm_num)) _ _
  weakU := a.curvature _ _ a.test_v
  weakZ := a.curvature _ _ a.test_Z
  source := a.potential _ _ a.test_v
  constant := by
    have h := a.potential _ _ a.test_one
    simp only [inner₀,zero_mul,Complex.zero_re,integral_zero,zero_add,one_mul] at h
    exact h.symm
  Zpos := a.Zpos
  iz2 := a.integrable (F := fun x => x.2.2.2.1^2) (by fun_prop)
  m i := ∫ s, a.Z ((a.lifts i).proj (point s 0)) ∂arc L
  tested := by
    have h := a.potential _ _ a.test_Z
    simp only [inner_self] at h
    have i := a.integrable (F := fun x => ‖x.2.2.2.2‖^2) (by fun_prop)
    have j := a.integrable (F := fun x => 2*x.2.2.2.1^2) (by fun_prop)
    rw [h,integral_add i j,integral_const_mul]
    simp only [sq]
  up i hi := by
    have h := (a.right i hi).trace (by norm_num [Source.w]) (a.covering i hi) a.continuous.2.1 a.measurable_dZ
      (a.bounded.imp fun _ h p => (h p).2)
    simpa only [one_mul] using h
  down i hi := by
    have h := (a.left i hi).trace (by norm_num [Source.w]) (a.covering i hi) a.continuous.2.1 a.measurable_dZ
      (a.bounded.imp fun _ h p => (h p).2)
    simpa only [neg_one_mul] using h
  form := a.form
  invariant w hw := by
    rcases hw with rfl|rfl
    · exact a.transport (a.integrable (F := fun x => ‖x.1‖^2*x.2.2.2.1) (by fun_prop))
        fun g => Filter.Eventually.of_forall (a.motion_Z g)
    · exact a.transport (a.integrable (F := fun x => ‖x.1‖^2*‖x.2.2.2.2‖^2) (by fun_prop))
        fun g => (a.motion_dZ g).mono fun p h => by rw [h]
  ie := a.integrable (F := fun x => ‖x.1‖^2) (by fun_prop)
  iv := a.integrable (F := fun x => x.2.1^2) (by fun_prop)
  iu := a.integrable_pairing (f := fun x => x.2.2.1) (by fun_prop)
  ig := a.integrable (F := fun x => ‖x.2.2.1‖^2) (by fun_prop)
  ia := a.integrable_pairing (f := fun x => x.2.2.2.2) (by fun_prop)
  idot := a.integrable (F := fun x => inner₀ x.2.2.1 x.2.2.2.2) (inner_continuous (by fun_prop) (by fun_prop))
  iz := a.integrable (F := fun x => x.2.2.2.1) (by fun_prop)
  ih := a.integrable (F := fun x => ‖x.2.2.2.2‖^2) (by fun_prop)
  iw := a.integrable (F := fun x => ‖x.1‖^2*‖x.2.2.2.2‖^2) (by fun_prop)
  iev := a.integrable (F := fun x => ‖x.1‖^2*x.2.1) (by fun_prop)
  iez := a.integrable (F := fun x => ‖x.1‖^2*x.2.2.2.1) (by fun_prop)
  ivz := a.integrable (F := fun x => x.2.1*x.2.2.2.1) (by fun_prop)
  irv := a.integrable (F := fun x => reaction (‖x.1‖^2) x.2.1*x.2.1) (by unfold reaction; fun_prop)
  irz := a.integrable (F := fun x => reaction (‖x.1‖^2) x.2.1*x.2.2.2.1) (by unfold reaction; fun_prop)
end WeakFields

namespace WeakFields
variable {t L : ℝ} (a : WeakFields t L)

/-- The reference energy along a curve in terms of the traces of φ. -/
theorem axis {i : ℕ} (h : i ∈ range 21) (s : ℝ) :
    a.toHarmonic.X i s^2+a.toHarmonic.Y i s^2 = ‖a.m ((a.lifts i).proj (point s 0))‖^2 := by
  have n := ((a.form i h).flat (reference_pos a.reference)).localNorm 0 s
  change ‖(a.form i h).flatten (s+Strip.Holomorphic.height 0*Complex.I)‖^2 = _ at n
  rw [cosh_zero,one_pow,one_mul,←Complex.normSq_eq_norm_sq,Complex.normSq_apply] at n
  change _ = ‖evaluate _ _‖^2
  rw [←n,HarmonicFields.X,HarmonicFields.Y,dif_pos h,dif_pos h]
  change (((a.form i h).flatten _).re)^2+(((a.form i h).flatten _).im)^2 = _
  ring

theorem axis_periodic {i : ℕ} (h : i ∈ range 21) :
    Function.Periodic (fun s => ‖a.m ((a.lifts i).proj (point s 0))‖^2) L := by
  intro s
  have k := ((a.form i h).periodic (reference_pos a.reference)).period _
    (Strip.Holomorphic.line_mem (Strip.Holomorphic.height_lt 0) s)
  change ‖a.m ((a.lifts i).proj (point (s+L) 0))‖^2 = ‖a.m ((a.lifts i).proj (point s 0))‖^2
  have n (s : ℝ) := ((a.form i h).flat (reference_pos a.reference)).localNorm 0 s
  have n₁ := n (s+L)
  have n₂ := n s
  change ‖(a.form i h).flatten (((s+L:ℝ):ℂ)+Strip.Holomorphic.height 0*Complex.I)‖^2 = _ at n₁
  change ‖(a.form i h).flatten (s+Strip.Holomorphic.height 0*Complex.I)‖^2 = _ at n₂
  rw [show (((s+L:ℝ):ℂ)+Strip.Holomorphic.height 0*Complex.I) =
    s+Strip.Holomorphic.height 0*Complex.I+L by push_cast; ring,k,n₂,cosh_zero,one_pow,one_mul,one_mul] at n₁
  exact n₁.symm

/-- The change of parameter from a curve to its image. -/
def parameter (g : Fin 168) (i : Fin 21) : ℝ ≃ᵐ ℝ :=
  Turn.turn (reference_pos a.reference) (a.side g i) (a.shift g i) (a.side_unit g i)

theorem rotated (g : Fin 168) (i : Fin 21) : ∀ᵐ s ∂arc L,
    ‖evaluate (a.row ((a.lifts i).proj (point s 0))) (a.orbit.col g)‖^2 =
      a.toHarmonic.X (a.perm g i) (a.parameter g i s)^2+a.toHarmonic.Y (a.perm g i) (a.parameter g i s)^2 := by
  have hr : (a.perm g i).val ∈ range 21 := mem_range.mpr (a.perm g i).isLt
  unfold arc
  rw [←restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  obtain ⟨n,hn⟩ := Turn.raw_spec (reference_pos a.reference) (a.side g i) (a.shift g i) s
  have q := (a.axis_periodic hr).int_mul n (a.side g i*s+a.shift g i)
  rw [a.axis hr,parameter,Turn.turn_apply _ _ _ _ hs,hn]
  refine Eq.trans ?_ q.symm
  change _ = ‖a.m ((a.lifts (a.perm g i)).proj (point (a.side g i*s+a.shift g i) 0))‖^2
  rw [←a.motion_curve,m,a.motion_frame]
end WeakFields

open WolpertData in
/-- First variations of the lengths. The two tangent representations are the
explicit ones, so only the gradients and their equivariance are data. -/
structure WeakVariations {t L : ℝ} (a : Fields t L) (y : ℕ → ℝ) where
  v : Space
  norm : dot v v = t^2
  grad : ℕ → Space
  variation : ∀ i ∈ range 21, y i = dot (grad i) v
  f : ℕ → a.Ω → ℝ
  integrable : ∀ i ∈ range 21, Integrable (f i) a.μ
  nonneg : ∀ i ∈ range 21, ∀ p, 0 ≤ f i p
  mass : ∀ i ∈ range 21, (∫ p, f i p ∂a.μ) = dot (grad i) (grad i)
  form : ∀ i ∈ range 21, Quadratic (a.lifts i) (f i)
  self : ∀ i (hi : i ∈ range 21), dot (grad i) (grad i) =
    ∫ s, ((point s 0 : ℂ)^2*(form i hi).φ (point s 0)).re ∂arc L
  sign : ℝ
  orientation : sign = 1 ∨ sign = -1
  crossings : ∀ i ∈ range 21, ∀ j ∈ range 21,
    dot (grad i) (turn (grad j)) = (sign*2*triangleAngle L)*(Darts.cosineEntry i j:ℝ)
  act : Act
  equivP : ∀ g i j, combo ((Fano.six true).R g i) (entriesP grad) j = entriesP grad i (act g j)
  equivQ : ∀ g i j, combo ((Fano.six false).R g i) (entriesQ grad) j = entriesQ grad i (act g j)

variable {t L : ℝ}

open WolpertData in
def WeakVariations.toHarmonic {a : Fields t L} {y : ℕ → ℝ} (d : WeakVariations a y) :
    HarmonicVariations a y where
  v := d.v
  norm := d.norm
  grad := d.grad
  variation := d.variation
  f := d.f
  integrable := d.integrable
  nonneg := d.nonneg
  mass := d.mass
  form := d.form
  self := d.self
  sign := d.sign
  orientation := d.orientation
  crossings := d.crossings
  act := d.act
  equivP := d.equivP
  equivQ := d.equivQ
  translate := Projective.relative
  identity := Projective.unit
  plus := Fano.six true
  minus := Fano.six false

/-- A deformation described by its fields, first variations and periods. The
frame along each curve is a continuous choice of phases. -/
structure WeakDeformation (t L : ℝ) (x : Box.Point) where
  fields : WeakFields t L
  variations : WeakVariations fields.toHarmonic.toFields (fun i => ∫ s, fields.toHarmonic.X i s ∂arc L)
  period : ∀ i ∈ range 21, Period L (fields.toHarmonic.X i) (fields.toHarmonic.Y i) (fields.toHarmonic.toFields.surface.u i) x
  basis : Fin 21 → ℝ → SixVector
  regular : ∀ i j, ContinuousOn (fun s => basis i s j) (Set.Icc 0 L)
  phase : ∀ (i : Fin 21) s y, ‖evaluate (basis i s) y‖ =
    ‖evaluate (fields.row ((fields.lifts i).proj (point s 0))) y‖

def WeakDeformation.toDeformation {x : Box.Point} (d : WeakDeformation t L x) :
    Deformation t L x :=
  HarmonicDeformation.toDeformation {
    fields := d.fields.toHarmonic
    variations := d.variations.toHarmonic
    period := d.period
    rotation := Rotation.action d.fields.seed d.fields.seed_norm
    basis := d.basis
    regular := d.regular
    localChart := fun i s _ y => by
      have k := d.fields.localChart ((d.fields.lifts i).proj (point s 0)) y
      exact ⟨k.q,k.analytic,k.value.trans (d.phase i s y).symm,k.integrable,k.embedded⟩
    perm := d.fields.perm
    parameter := d.fields.parameter
    isometry := fun g i => Turn.turn_preserving _ _ _ _
    along := fun g i => (d.fields.rotated g i).mono fun s h => by
      rw [d.phase]; exact h }

#print axioms WeakDeformation.toDeformation
#print axioms minimum_sign
#print axioms WeakFields.toHarmonic
end
end Klein.Core.Cylinder
