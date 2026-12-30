import LTest

/-! # Smooth subdomain of the canonical test system

Restrict the chosen representatives by smoothness at every center.
The original chart, its lift and their normalization are unchanged.
-/
namespace Bolza.Poincare.Center
open Tube Complex Crossing Filter Topology Metric Set MeasureTheory
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 24000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    {p : X → ℂ → X} (c : Centered p) (μ : Measure X) [IsFiniteMeasure μ]

def smoothDomain : Submodule ℝ (Lp ℂ 2 μ) where
  carrier := {u | ∃ t : (canonical c μ).tests, t.val = u ∧
    ∀ x, ContDiffAt ℝ ∞ ((canonical c μ).chart t x) 0}
  zero_mem' := by
    refine ⟨0,rfl,fun x => ?_⟩
    rw [map_zero,Pi.zero_apply]
    exact contDiffAt_const
  add_mem' := by
    rintro _ _ ⟨u,rfl,h⟩ ⟨v,rfl,k⟩
    refine ⟨u+v,rfl,fun x => ?_⟩
    rw [map_add,Pi.add_apply]
    exact (h x).add (k x)
  smul_mem' := by
    rintro r _ ⟨u,rfl,h⟩
    refine ⟨r • u,rfl,fun x => ?_⟩
    rw [map_smul,Pi.smul_apply]
    exact contDiffAt_const.smul (h x)

theorem smoothDomain_le : smoothDomain c μ ≤ (canonical c μ).tests := by
  rintro _ ⟨u,rfl,_⟩
  exact u.property

def forgetSmooth : smoothDomain c μ →ₗ[ℝ] (canonical c μ).tests :=
  Submodule.inclusion (smoothDomain_le c μ)

def smoothCanonical : Tests c μ where
  tests := smoothDomain c μ
  chart := (canonical c μ).chart.comp (forgetSmooth c μ)
  center t := (canonical c μ).center (forgetSmooth c μ t)
  smooth t := (canonical c μ).smooth (forgetSmooth c μ t)
  compatible t := (canonical c μ).compatible (forgetSmooth c μ t)
  finite_quad t := (canonical c μ).finite_quad (forgetSmooth c μ t)
  finite_scalar t := (canonical c μ).finite_scalar (forgetSmooth c μ t)

theorem smooth_chart (t : (smoothCanonical c μ).tests) (x : X) :
    ContDiffAt ℝ ∞ ((smoothCanonical c μ).chart t x) 0 := by
  obtain ⟨u,e,h⟩ := (show t.val ∈ smoothDomain c μ from t.property)
  have k : forgetSmooth c μ t = u := Subtype.ext e.symm
  change ContDiffAt ℝ ∞ ((canonical c μ).chart (forgetSmooth c μ t) x) 0
  rw [k]
  exact h x

theorem smooth_rotates (s : Stokes c μ) :
    ((smoothCanonical c μ).core s).diskTests.Rotates := by
  intro t
  let v : domain c μ := forgetSmooth c μ t
  let u : (canonical c μ).tests := (-I) • v
  have e (x : X) : (canonical c μ).chart u x =
      fun z => -I * (smoothCanonical c μ).chart t x z := by
    change (lift c μ ((-I) • v)).val x = fun z => -I * (lift c μ v).val x z
    rw [map_smul,Submodule.coe_smul,Pi.smul_apply]
    rfl
  have a : u.val ∈ smoothDomain c μ := by
    refine ⟨u,rfl,fun x => ?_⟩
    rw [e]
    exact contDiffAt_const.mul (smooth_chart c μ t x)
  exact ⟨⟨u.val,a⟩,Eventually.of_forall e⟩

variable {c μ} [BorelSpace X] [μ.IsOpenPosMeasure]
theorem Probe.as_smooth {f : X → ℂ} (s : Stokes c μ)
    (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (h : ∀ x, ContDiffAt ℝ ∞ (diskForm c f x) 0) :
    ∃ t : ((smoothCanonical c μ).core s).diskTests.tests,
      ∀ x, ((smoothCanonical c μ).core s).diskTests.chart t x =ᶠ[𝓝 0] diskForm c f x := by
  obtain ⟨t,e⟩ := Probe.as_canonical s m (f:=f)
    (fun x => (h x).of_le (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top)))
  have a : t.val ∈ smoothDomain c μ :=
    ⟨t,rfl,fun x => (h x).congr_of_eventuallyEq (e x)⟩
  exact ⟨⟨t.val,a⟩,e⟩

#print axioms smooth_chart
#print axioms smooth_rotates
#print axioms Probe.as_smooth
end
end Bolza.Poincare.Center
