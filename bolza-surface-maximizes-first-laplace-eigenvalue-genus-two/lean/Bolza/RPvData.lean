import RPrimitive
import RealAntiderivative

/-! # Integrating local first-kind coefficients

In a coordinate T the first-kind pullback has analytic coefficient a.
The chart only has to describe the ordinary points off its centre, since
a repeated visit to the centre compares a potential to itself.
-/
namespace Bolza.Geo.Natural.PrimitiveChart
open Filter Topology
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

abbrev FinitePoint (q : Quintic) := {r : ℂ × ℂ // r.2^2 = q.f r.1}

variable {q : Quintic} {f : ℂ → ℂ} {p : q.Curve}

structure Chart (q : Quintic) (f : ℂ → ℂ) (p : q.Curve) where
  T : q.Curve → ℂ
  a : ℂ → ℂ
  X : ℂ → ℂ
  analytic : AnalyticAt ℂ a (T p)
  regular : ∀ z : FinitePoint q, p = some z → z.val.2 ≠ 0 →
    T = q.xCoord ∧ a (T p) = f z.val.1 / z.val.2
  pull : ∀ (γ : ℂ → q.Curve) (t : ℂ), Param γ t → γ t = p →
    ContDiffAt ℝ ∞ (T ∘ γ) t ∧ ∀ᶠ s in 𝓝 t, γ s ≠ p →
      ∃ z : FinitePoint q, γ s = some z ∧ z.val.2 ≠ 0 ∧
        (q.xCoord ∘ γ) =ᶠ[𝓝 s] X ∘ T ∘ γ ∧
        AnalyticAt ℂ X (T (γ s)) ∧
        a (T (γ s)) = f z.val.1 * deriv X (T (γ s)) / z.val.2

structure Spec (q : Quintic) (f : ℂ → ℂ) (p : q.Curve) (A : q.Curve → ℂ) : Prop where
  regular : ∀ z : FinitePoint q, p = some z → z.val.2 ≠ 0 →
    ∃ Φ : ℂ → ℂ, HasDerivAt Φ (f z.val.1 / z.val.2) z.val.1 ∧ A = Φ ∘ q.xCoord
  pull : ∀ (γ : ℂ → q.Curve) (t : ℂ), Param γ t → γ t = p →
    ContDiffAt ℝ ∞ (A ∘ γ) t ∧ ∀ᶠ s in 𝓝 t, γ s ≠ p →
      ∃ z : FinitePoint q, γ s = some z ∧ z.val.2 ≠ 0 ∧
        DifferentiableAt ℝ (q.xCoord ∘ γ) s ∧
        ∀ v, fderiv ℝ (A ∘ γ) s v =
          f z.val.1 / z.val.2 * fderiv ℝ (q.xCoord ∘ γ) s v

theorem Chart.integrate (C : Chart q f p) : ∃ A, Spec q f p A := by
  obtain ⟨F,hF,dF⟩ := localAntiderivative C.a _ C.analytic
  refine ⟨F ∘ C.T,?_,?_⟩
  · intro z e h
    obtain ⟨w,k⟩ := C.regular z e h
    refine ⟨F,?_,by rw [w]⟩
    have d : HasDerivAt F (C.a (C.T p)) (C.T p) := by
      rw [hasDerivAt_iff_hasFDerivAt]
      refine hasFDerivAt_of_restrictScalars ℝ (hF.differentiableAt (by simp)).hasFDerivAt ?_
      ext v
      exact (mul_comm v _).trans (dF.self_of_nhds v).symm
    rw [k,w,e] at d
    exact d
  intro γ t h e
  obtain ⟨sm,k⟩ := C.pull γ t h e
  rw [← congrArg C.T e] at dF hF
  have smooth : ContDiffAt ℝ ∞ (F ∘ (C.T ∘ γ)) t := hF.comp t sm
  refine ⟨smooth,?_⟩
  have f₁ : ContDiffAt ℝ 1 F ((C.T ∘ γ) t) := hF.of_le (by simp)
  have s₁ : ContDiffAt ℝ 1 (C.T ∘ γ) t := sm.of_le (by simp)
  filter_upwards [k,s₁.eventually (by simp),sm.continuousAt.eventually (f₁.eventually (by simp)),
    sm.continuousAt.eventually dF] with s hs ds fs hds n
  obtain ⟨z,u,v,eq,ax,g⟩ := hs n
  have ht := (ds.differentiableAt le_rfl).hasFDerivAt
  have dx := (ax.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp s ht
  have df := (fs.differentiableAt le_rfl).hasFDerivAt.comp s ht
  refine ⟨z,u,v,dx.differentiableAt.congr_of_eventuallyEq eq,?_⟩
  intro b
  rw [eq.fderiv_eq,dx.fderiv,Function.comp_assoc,df.fderiv]
  change fderiv ℝ F (C.T (γ s)) (fderiv ℝ (C.T ∘ γ) s b) =
    f z.val.1 / z.val.2 * (fderiv ℝ (C.T ∘ γ) s b * deriv C.X (C.T (γ s)))
  simp only [Function.comp_apply] at hds
  rw [hds,g]
  ring

theorem potentials (C : ∀ p : q.Curve, Nonempty (Chart q f p)) :
    Nonempty (Potentials q f) := by
  choose A hA using fun p => (C p).some.integrate
  refine ⟨⟨A,fun γ t h => ((hA _).pull γ t h rfl).1,?_,?_⟩⟩
  · intro γ t h
    filter_upwards [((hA _).pull γ t h rfl).2] with s hs
    by_cases e : γ s = γ t
    · rw [e]
    obtain ⟨z,ez,n,d,k⟩ := hs e
    obtain ⟨Φ,u,v⟩ := (hA _).regular z ez n
    have w : HasDerivAt Φ (f z.val.1 / z.val.2) ((q.xCoord ∘ γ) s) := by
      rw [Function.comp_apply,ez]
      exact u
    rw [v,Function.comp_assoc,((w.hasFDerivAt.restrictScalars ℝ).comp s d.hasFDerivAt).fderiv]
    exact ContinuousLinearMap.ext fun b => (k b).trans (mul_comm _ _)
  · intro z hz
    obtain ⟨Φ,u,v⟩ := (hA _).regular z rfl hz
    exact ⟨Φ,u,fun _ _ _ _ => by rw [v,Function.comp_assoc]⟩

#print axioms potentials
end
end Bolza.Geo.Natural.PrimitiveChart
