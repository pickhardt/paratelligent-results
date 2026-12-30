import RealConformal

/-! Local primitives of a first-kind differential and their periods.
A C¹ arc can be specified locally in a smooth parameter. These laws
involve only a target curve, with no marked map from another surface. -/
namespace Bolza.Geo.Natural
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge Filter Topology
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 2000000

variable {q : Quintic}

def Param (γ : ℂ → q.Curve) (t : ℂ) : Prop :=
  ∃ r : Bool, ∃ u v : ℂ → ℂ,
    ContDiffAt ℝ ∞ u t ∧ ContDiffAt ℝ ∞ v t ∧
    ∀ᶠ z in 𝓝 t, (v z ^ 2 = if r then q.rev (u z) else q.f (u z)) ∧
      γ z = if r then q.inf (u z,v z) else q.aff (u z,v z)

def Arc (γ : ℝ → q.Curve) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ (φ : ℂ → q.Curve) (x : ℝ → ℂ),
    Param φ (x t) ∧ (∀ s ∈ Set.Icc (0:ℝ) 1, DifferentiableAt ℝ x s) ∧
      ContinuousOn (deriv x) (Set.Icc (0:ℝ) 1) ∧ γ =ᶠ[𝓝 t] φ ∘ x

/-- Smooth local primitives at each point. Overlap compatibility is
stated by differentiating the locally constant differences of primitives.
At an ordinary point the primitive can be written in the x coordinate. -/
structure Potentials (q : Quintic) (g : ℂ → ℂ) where
  F : q.Curve → q.Curve → ℂ
  smooth : ∀ (γ : ℂ → q.Curve) t, Param γ t → ContDiffAt ℝ ∞ (F (γ t) ∘ γ) t
  coherent : ∀ (γ : ℂ → q.Curve) t, Param γ t → ∀ᶠ s in 𝓝 t,
    fderiv ℝ (F (γ t) ∘ γ) s = fderiv ℝ (F (γ s) ∘ γ) s
  regular : ∀ z : {p : ℂ × ℂ // p.2^2 = q.f p.1}, z.val.2 ≠ 0 →
    ∃ Φ : ℂ → ℂ, HasDerivAt Φ (g z.val.1 / z.val.2) z.val.1 ∧
      ∀ (γ : ℂ → q.Curve) t, Param γ t → γ t = some z →
        F (some z) ∘ γ =ᶠ[𝓝 t] Φ ∘ (q.xCoord ∘ γ)

def Primitives (h : IntegralHomology) (paths : ∀ q : Quintic, Paths q) : Prop :=
  ∀ (q : Quintic) (g : ℂ → ℂ), q.FirstKind g → ∃ A : Potentials q g,
    ∀ (γ : ℝ → q.Curve), Arc γ → γ 1 = γ 0 →
      (∫ t in Set.Ioc (0:ℝ) 1, deriv (A.F (γ t) ∘ γ) t) =
        ∑ j, (h.read q (fun t => γ t) j : ℂ) * (paths q).period g j

theorem Param.differentiable {γ : ℂ → q.Curve} {t : ℂ} (e : Param γ t)
    (hn : γ t ≠ none) : DifferentiableAt ℝ (q.xCoord ∘ γ) t := by
  obtain ⟨r,u,v,hu,_,eq⟩ := e
  have d := hu.differentiableAt (by simp)
  cases r with
  | false =>
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [eq] with z hz
    obtain ⟨he,ha⟩ := hz
    change v z ^ 2 = q.f (u z) at he
    change γ z = q.aff (u z,v z) at ha
    rw [Function.comp_apply,ha,q.aff_eq _ he]
    rfl
  | true =>
    have h : u t ≠ 0 := by
      intro k
      have a : γ t = q.inf (u t,v t) := eq.self_of_nhds.2
      exact hn (by simp [a,Quintic.inf,k])
    refine (d.inv h).congr_of_eventuallyEq ?_
    filter_upwards [eq,hu.continuousAt.eventually_ne h] with z hz nz
    obtain ⟨he,ha⟩ := hz
    change v z ^ 2 = q.rev (u z) at he
    change γ z = q.inf (u z,v z) at ha
    have e : (v z / u z ^ 3) ^ 2 = q.f (u z)⁻¹ := by
      rw [div_pow,he,Quintic.rev,← pow_mul]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ nz)
    rw [Function.comp_apply,ha,Quintic.inf,if_neg nz,q.aff_eq _ e]
    rfl

#print axioms Param.differentiable
end
end Bolza.Geo.Natural
