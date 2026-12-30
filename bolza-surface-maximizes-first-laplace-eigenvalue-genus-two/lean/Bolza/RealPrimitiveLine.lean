import RealLine
import RealDeRham

/-! The residual period problem on the reference curve. Integrability
along a regular cycle follows from a local primitive in the x chart,
without a regularity hypothesis on the measurable unit frame. -/
namespace Bolza.Geo
open PC PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def PrimitiveLaw (ρ : Point → ℝ) (basis : Fin 4 → Cycle) : Prop :=
  ∀ α : TangentForm, LocallyExact ρ α → (∀ i, line ρ (basis i) α = 0) →
    ∃ w : functions, ∀ p, P (abscissa p) ≠ 0 → ∀ v, α p v = dw ρ w p v

def AnalyticPrimitive : Prop :=
  ∀ (f : ℂ → ℂ) (t : ℂ), AnalyticAt ℂ f t → ∃ F : ℂ → ℂ, ContDiffAt ℝ ∞ F t ∧
    ∀ᶠ s in 𝓝 t, ∀ v : ℂ, fderiv ℝ F s v = f s * v

def harmonicForm (ρ : Point → ℝ) (x y : Weights) : TangentForm :=
  fun p v => oneForm ρ x p * v + conj (oneForm ρ y p * v)

theorem Reference.components (r : Reference) (v : Ambient) :
    ∃ x y, v = vector r x + bar (vector r y) := by
  let t := r.marking v
  refine ⟨fun i => Fixed.scale⁻¹ * t.1 i,fun i => conj (Fixed.scale⁻¹ * t.2 i),?_⟩
  refine (r.undo v).symm.trans ?_
  change r.synthesis t = _
  rw [r.synth]
  funext i
  simp [vector,bar]
  ring

variable {ρ : Point → ℝ}

theorem LocallyExact.line_integrable {α : TangentForm} (e : LocallyExact ρ α) (v : Cycle) :
    IntegrableOn (fun s => α (visit v s) (speed ρ v s)) (Set.Ioc (0:ℝ) 1) := by
  suffices h : ContinuousOn (fun s => α (visit v s) (speed ρ v s)) (Set.Icc (0:ℝ) 1) from
    (h.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  intro t ht
  let p := visit v t
  have hp := visit_regular v t ht
  let g : CurveGerm := ⟨false,abscissa p,id,LocalX.root p,analyticAt_id,
    LocalX.analytic p hp,Eventually.of_forall (LocalX.equation p hp)⟩
  obtain ⟨f,hf,equation⟩ := e g
  have c : ContDiffAt ℝ 1 f (v.x t) := by
    rw [← visit_x v t ht]
    exact hf.of_le (by simp)
  have hd : ContinuousAt (fderiv ℝ f) (v.x t) :=
    (c.fderiv_right (m := 0) (by simp)).continuousAt
  have ev : Continuous (fun a : (ℂ →L[ℝ] ℂ) × ℂ => a.1 a.2) :=
    continuous_fst.clm_apply continuous_snd
  have h : ContinuousWithinAt (fun s => fderiv ℝ f (v.x s) (deriv v.x s)) (Set.Icc (0:ℝ) 1) t :=
    ev.continuousAt.comp_continuousWithinAt
      ((hd.comp_continuousWithinAt (v.x_cont t ht)).prodMk (v.smooth t ht))
  have toGerm : Tendsto v.x (𝓝 t) (𝓝 g.t) := by
    change Tendsto v.x (𝓝 t) (𝓝 (abscissa (visit v t)))
    rw [visit_x v t ht]
    exact (v.diff t ht).continuousAt
  refine h.congr_of_eventuallyEq_of_mem ?_ ht
  filter_upwards [self_mem_nhdsWithin,(visit_local v t ht).filter_mono nhdsWithin_le_nhds,
    (toGerm.eventually equation).filter_mono nhdsWithin_le_nhds] with s hs hvisit he
  change visit v s = g.point (v.x s) at hvisit
  rw [show g.abscissa = id from rfl,deriv_id,← hvisit] at he
  simpa only [speed,mul_one] using he (visit_regular v s hs) (deriv v.x s)

theorem subtract_harmonic (d : Density ρ) (v : Cycle) (α : TangentForm)
    (ha : LocallyExact ρ α) (x y : Weights) :
    line ρ v (α - harmonicForm ρ x y) = line ρ v α - linePeriod v 0 x y := by
  have along (s : ℝ) (hs : s ∈ Set.Ioc (0:ℝ) 1) :
      harmonicForm ρ x y (visit v s) (speed ρ v s) = cycleModes v x y s := by
    have h := Set.Ioc_subset_Icc_self hs
    rw [harmonicForm,along_cycle ρ d.positive v x s h,along_cycle ρ d.positive v y s h]
    rfl
  rw [line,line,linePeriod,v.closedX,v.closedY,sub_self,zero_add]
  change _ = _ - ∫ s in Set.Ioc (0:ℝ) 1, cycleModes v x y s
  rw [← integral_sub (ha.line_integrable v) (cycleModes_int v x y)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  simp only [Pi.sub_apply,along s hs]

#print axioms Reference.components
#print axioms LocallyExact.line_integrable
#print axioms subtract_harmonic
end
end Bolza.Geo
