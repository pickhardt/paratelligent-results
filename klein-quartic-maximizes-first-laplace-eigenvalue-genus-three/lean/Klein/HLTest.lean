import HLMetric
import HLDisk
import GLCompare
namespace Klein.Stability
open MeasureTheory Real
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4700000
set_option maxRecDepth 27000

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {t g eig : ℝ}

theorem compactInt {V : Type} [NormedAddCommGroup V] {f : S → V} (c : Continuous f) :
    Integrable f μ := by
  rw [← integrableOn_univ]
  exact c.continuousOn.integrableOn_compact isCompact_univ

/-- Use the pullbacks of scalar functions in a common compact collection
of closed coordinate tiles. Only the two gradients need different frames. -/
structure CoFrame (μ : Measure S) (t eig : ℝ) where
  m : S → ℂ
  cm : Continuous m
  metric : Metric m
  disk : ∀ x, Centered (m x) t
  l2 : (∫ x, ‖m x‖^2 ∂μ) = t^2
  volume : (∫ x, metric.jac x ∂μ) = 8*π
  smooth : (S → ℝ) → Prop
  grad : (S → ℝ) → S → ℂ
  target : (S → ℝ) → S → ℂ
  one : smooth (fun _ => 1)
  constant : ∀ x, grad (fun _ => 1) x = 0
  shift : ∀ f, smooth f → ∀ c : ℝ, smooth (fun x => f x-c) ∧
    target (fun x => f x-c) = target f
  cont : ∀ f, smooth f → Continuous f ∧ Continuous (grad f) ∧ Continuous (target f)
  pull : ∀ f, smooth f → ∀ x, grad f x =
    (exp (metric.u x):ℂ) * (target f x + shear (m x) (target f x))
  gap : ∀ f, smooth f → (∫ x, metric.jac x*f x ∂μ) = 0 →
    eig * (∫ x, metric.jac x*(f x)^2 ∂μ) ≤ ∫ x, metric.jac x*‖target f x‖^2 ∂μ

namespace CoFrame
variable (a : CoFrame μ t eig)

def Mode (g : ℝ) (f : S → ℝ) := a.smooth f ∧ ∀ h, a.smooth h →
  (∫ x, ⟪a.grad f x, a.grad h x⟫_ℝ ∂μ) = g*(∫ x, f x*h x ∂μ)

omit [CompactSpace S] [T2Space S] [BorelSpace S] [IsFiniteMeasure μ] in
theorem small (lo : 0 ≤ t) (hi : t ≤ 0.065) (x : S) : ‖a.m x‖ < 1 :=
  lt_of_le_of_lt ((a.disk x).bound lo) (by linarith)

theorem weight (lo : 0 ≤ t) : Weight μ a.m t :=
  ⟨Filter.Eventually.of_forall (fun x => (a.disk x).bound lo),compactInt (a.cm.norm.pow 2),a.l2⟩

omit [CompactSpace S] [T2Space S] [BorelSpace S] [IsFiniteMeasure μ] in
theorem jacContinuous : Continuous a.metric.jac := by
  unfold Metric.jac
  exact ((Real.continuous_exp.comp a.metric.continuous).pow 2).mul
    (continuous_const.sub (a.cm.norm.pow 2))

theorem test {f : S → ℝ} (hf : a.smooth f) (lo : 0 ≤ t) (hi : t ≤ 0.065) :
    ∃ c : ℝ, Integrable (fun x => a.metric.jac x*(f x-c)^2) μ ∧
      eig * (∫ x, a.metric.jac x*(f x-c)^2 ∂μ) ≤ ∫ x, energy (a.m x) (a.grad f x) ∂μ := by
  let M := ∫ x, a.metric.jac x*f x ∂μ
  let c := M/(8*π)
  have h := (a.cont f hf).1
  obtain ⟨s,v⟩ := a.shift f hf c
  have z : (∫ x, a.metric.jac x*(f x-c) ∂μ) = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub (compactInt (a.jacContinuous.mul h))
      (compactInt (a.jacContinuous.mul continuous_const)),integral_mul_const,a.volume]
    change M-8*π*c = 0
    unfold c
    field_simp
  have q := a.gap _ s z
  rw [v] at q
  refine ⟨c,compactInt (a.jacContinuous.mul ((h.sub continuous_const).pow 2)),q.trans_eq ?_⟩
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x =>
    covector (a.small lo hi x) (a.pull f hf x)))

theorem row {f : S → ℝ} (mode : a.Mode g f) (gp : 0 < g) (lo : 0 ≤ t) (hi : t ≤ 0.065) :
    Row μ g eig a.m (fun x => exp (a.metric.u x)^2) f (a.grad f) := by
  obtain ⟨h,k,_⟩ := a.cont f mode.1
  have hs : Continuous (fun x => shear (a.m x) (a.grad f x)) := by
    exact a.cm.mul (Complex.continuous_conj.comp k)
  refine ⟨compactInt h,?_,compactInt (h.pow 2),compactInt (k.norm.pow 2),?_,?_,?_,
    compactInt ((a.cm.norm.pow 2).mul (h.norm.pow 2)),
    compactInt ((a.cm.norm.pow 2).mul (k.norm.pow 2)),a.test mode.1 lo hi⟩
  · have e := mode.2 _ a.one
    simp only [a.constant,inner_zero_right,integral_zero,mul_one] at e
    exact (mul_eq_zero.mp e.symm).resolve_left gp.ne'
  · have e := mode.2 f mode.1
    simpa only [real_inner_self_eq_norm_sq,base,pow_two] using e
  · exact compactInt (continuous_const.mul (k.inner hs))
  · exact compactInt (((k.sub hs).norm.pow 2).div
      (continuous_const.sub (a.cm.norm.pow 2)) (fun x => by
        have u := a.small lo hi x
        change (1:ℝ) - ‖a.m x‖^2 ≠ 0
        nlinarith [norm_nonneg (a.m x)]))

#print axioms row
end CoFrame
end
end Klein.Stability
