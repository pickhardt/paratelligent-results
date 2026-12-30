import RealHomology

/-! Single-pole differentials and a local parameter.

The coordinate at infinity may be any analytic inverse pair on the
reciprocal curve. Series describe the actual pullback of f(x,y) dx.
When the first differential is holomorphic the residue of the product
of its primitive with the second differential is a finite sum indexed
by the pole order of the latter. -/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge Filter Topology
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

namespace InfinityChart

/-- Local inverse germs for the reciprocal plane curve near infinity. -/
structure LocalParameter (P : ℂ → ℂ × ℂ) (Q : ℂ × ℂ → ℂ) : Prop where
  center : P 0 = (0,0)
  analytic : AnalyticAt ℂ P 0
  inverse : AnalyticAt ℂ Q (0,0)
  equation : ∀ᶠ t in 𝓝 (0:ℂ), (P t).2 ^ 2 = (P t).1 - (P t).1 ^ 5
  left : ∀ᶠ t in 𝓝 (0:ℂ), Q (P t) = t
  right : ∀ᶠ q in 𝓝 ((0:ℂ),(0:ℂ)), q.2^2 = q.1 - q.1^5 → P (Q q) = q

variable {P : ℂ → ℂ × ℂ} {Q : ℂ × ℂ → ℂ}

private theorem near_disk {t : ℂ} (ht : ‖t‖ < 1) : ∀ᶠ s in 𝓝 t, ‖s‖ < 1 :=
  continuous_norm.continuousAt.eventually (gt_mem_nhds ht)

theorem IsChart.localParameter (h : IsChart P Q) : LocalParameter P Q where
  center := h.point_zero
  analytic := h.analytic_point 0 (by simp)
  inverse := h.analytic_coordinate (0,0) (by simp)
  equation := (near_disk (t := 0) (by simp)).mono h.equation
  left := (near_disk (t := 0) (by simp)).mono h.left_inverse
  right := by
    have c : Continuous (fun q : ℂ × ℂ => ‖q.1‖) := continuous_fst.norm
    have b : ∀ᶠ q in 𝓝 ((0:ℂ),(0:ℂ)), ‖q.1‖ < 1 :=
      c.continuousAt.eventually (gt_mem_nhds (by simp))
    exact b.mono h.right_inverse

def affineX (P : ℂ → ℂ × ℂ) (t : ℂ) := 1 / (P t).1
def affineY (P : ℂ → ℂ × ℂ) (t : ℂ) := (P t).2 / (P t).1^3

def differential (P : ℂ → ℂ × ℂ) (f : Diff) (t : ℂ) :=
  deriv (affineX P) t * f (affineX P t) (affineY P t)

theorem IsChart.pullback (h : IsChart P Q) (f : Diff) (t : ℂ)
    (ht : ‖t‖ < 1) (hn : t ≠ 0) :
    differential P f t = deriv Infinity.x t * f (Infinity.x t) (Infinity.y t) := by
  have e : affineX P =ᶠ[𝓝 t] Infinity.x := by
    filter_upwards [near_disk ht,eventually_ne_nhds hn] with s hs hz
    simp [affineX,h.reciprocal s hs hz]
  have y : affineY P t = Infinity.y t := by
    have hx : Infinity.x t ≠ 0 := zpow_ne_zero _ hn
    simp only [affineY,h.reciprocal t ht hn]
    field_simp
  rw [differential,e.deriv_eq,e.eq_of_nhds,y]

/-- A Laurent expansion of a second-kind differential in parameter t.
The pole order is an upper bound, so analytic differentials are allowed. -/
structure Series (P : ℂ → ℂ × ℂ) (f : Diff) where
  coeff : ℤ → ℂ
  order : ℕ
  principal : ∀ k < -(order:ℤ), coeff k = 0
  residue : coeff (-1) = 0
  sum : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasSum (fun k : ℤ => coeff k * t^k) (differential P f t)

def IsChart.series (h : IsChart P Q) {f : Diff} (a : Expansion f) : Series P f where
  coeff := a.coeff
  order := (-(Classical.choose a.bounded)).toNat
  principal := by
    intro k hk
    apply Classical.choose_spec a.bounded
    omega
  residue := a.residue
  sum := by
    filter_upwards [(near_disk (t := 0) (by simp)).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hn
    rw [h.pullback f t ht hn]
    exact a.series t ht hn

namespace Series
open FormalMultilinearSeries
variable {f g : Diff} (a : Series P f) (b : Series P g)

/-- Absence of negative powers gives an analytic first-kind differential. -/
theorem first (ha : ∀ k < 0, a.coeff k = 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F =ᶠ[𝓝[≠] (0:ℂ)] differential P f := by
  let c (n : ℕ) := a.coeff n
  have e : ∀ᶠ t in 𝓝[≠] (0:ℂ), HasSum (fun n : ℕ => c n * t^n) (differential P f t) := by
    filter_upwards [a.sum] with t ht
    have inj : Function.Injective (fun n : ℕ => (n:ℤ)) := Int.ofNat_injective
    have s : ∀ k ∉ Set.range (fun n : ℕ => (n:ℤ)), a.coeff k * t^k = 0 := by
      intro k hk
      have neg : k < 0 := lt_of_not_ge (fun e => hk ⟨k.toNat,Int.toNat_of_nonneg e⟩)
      simp only [ha k neg,zero_mul]
    simpa only [Function.comp_def,zpow_natCast,c] using
      (inj.hasSum_iff (f := fun k : ℤ => a.coeff k * t^k) s).mpr ht
  let p := ofScalars ℂ c
  obtain ⟨z,hz,hne⟩ := (e.and (show ∀ᶠ z in 𝓝[≠] (0:ℂ), z ≠ 0 from
    self_mem_nhdsWithin)).exists
  have le : (‖z‖₊ : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    simpa only [p,ofScalars_norm,coe_nnnorm,norm_mul,norm_pow] using hz.summable.norm
  have pos : 0 < p.radius :=
    lt_of_lt_of_le (by simpa only [ENNReal.coe_pos] using nnnorm_pos.mpr hne) le
  refine ⟨ofScalarsSum c,(p.hasFPowerSeriesOnBall pos).analyticAt,?_⟩
  filter_upwards [e] with t ht
  rw [ofScalars_sum_eq]
  exact ht.tsum_eq

def finiteResidue : ℂ :=
  ∑ n ∈ Finset.Icc (0:ℤ) ((b.order:ℤ)-2),
    a.coeff n / ((n:ℂ)+1) * b.coeff (-2-n)

theorem finite_eq (ha : ∀ k < 0, a.coeff k = 0) :
    a.finiteResidue b = productResidue a.coeff b.coeff := by
  symm
  apply tsum_eq_sum
  intro n hn
  rw [Finset.mem_Icc] at hn
  by_cases e : n < 0
  · simp only [ha n e,zero_div,zero_mul]
  · rw [b.principal _ (by omega),mul_zero]

#print axioms first
#print axioms finite_eq
end Series
end InfinityChart

open InfinityChart

/-- Raw period comparison and the classical bilinear relation for a
first-kind differential and a single-pole second-kind differential.
The parameter is arbitrary. The two assertions use the same symplectic
basis of curves avoiding ramification. -/
structure SinglePole (c : IntegralHomology) where
  basis : Fin 4 → Cycle
  deRham : ∀ P Q, LocalParameter P Q → ∀ f : Diff, Regular f → Nonempty (Series P f) →
    ∀ v : Cycle, (∑ k, (c.read Quintic.base (Quintic.base.loop v.x v.y) k : ℂ) *
      rawPeriods basis f k) =
        ∫ t in Set.Ioc (0:ℝ) 1, deriv v.x t * f (v.x t) (v.y t)
  residue : ∀ P Q, LocalParameter P Q →
    ∀ f g : Diff, Regular f → Regular g →
    ∀ (a : Series P f) (b : Series P g),
      (∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ F =ᶠ[𝓝[≠] (0:ℂ)] differential P f) →
      Bilinear.cross (rawPeriods basis f) (rawPeriods basis g) =
        2 * (Real.pi:ℂ) * Complex.I * a.finiteResidue b

def SinglePole.meromorphic {c : IntegralHomology} (m : SinglePole c) : Meromorphic c where
  basis := m.basis
  deRham := by
    rintro f hf ⟨a⟩
    exact m.deRham _ _ chart.localParameter f hf ⟨chart.series a⟩
  residue := by
    intro P Q h f g hf hg a b ha
    have e := m.residue _ _ h.localParameter f g hf hg (h.series a) (h.series b)
      ((h.series a).first ha)
    rw [Series.finite_eq _ _ ha] at e
    exact e

#print axioms SinglePole.meromorphic
end
end Bolza.Geo
