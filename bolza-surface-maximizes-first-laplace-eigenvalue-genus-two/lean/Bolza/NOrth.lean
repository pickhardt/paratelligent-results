import NRecover
import NFiniteLift
import NSmoothRank
import NSmoothMultiply
import GMonicPhase
import GMonicArea

/-! # The missing part of the one-form decomposition

Orthogonality to smooth gradients is a weak holomorphicity condition.
Multiply by each of the monic differentials in turn. The two products
lie in a six-dimensional real space and have compatible polynomial
representatives, so division recovers the original one-form.
-/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts Metric Filter Topology Quasi.Surface
open Crossing Crossing.DiskOps Poincare.Center
open scoped InnerProductSpace ContDiff
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 750000
set_option maxRecDepth 29000

variable {ρ : Point → ℝ}

theorem Density.dense_of_orthogonal (a : Density ρ) (δ : functions →ₗ[ℂ] Forms ρ)
    (classify : ∀ f : Forms ρ, (∀ w, ⟪f,δ w⟫_ℂ = 0) → f ∈ a.space) :
    Dense {x : Forms ρ | ∃ w : functions, ∃ y ∈ a.space, x = δ w + y} := by
  let V := LinearMap.range δ ⊔ a.space
  have bot : Vᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro f hf
    have eq := (V.mem_orthogonal' f).mp hf
    have h : f ∈ a.space :=
      classify f fun w => eq (δ w) ((show LinearMap.range δ ≤ V from le_sup_left) ⟨w,rfl⟩)
    exact (inner_self_eq_zero (𝕜:=ℂ)).mp (eq f ((show a.space ≤ V from le_sup_right) h))
  have e : V.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.mpr bot
  intro x
  apply closure_mono (s:= (V : Set (Forms ρ))) _ (show x ∈ V.topologicalClosure by rw [e]; trivial)
  intro y hy
  obtain ⟨u,⟨w,rfl⟩,v,hv,e⟩ := Submodule.mem_sup.mp hy
  exact ⟨w,v,hv,e.symm⟩

namespace HyperbolicData
variable (m : HyperbolicData ρ) {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [BorelSpace X] [CompactSpace X]
    {p : X → ℂ → X} (c : Tube.Centered p) {ν : Measure X} [IsProbabilityMeasure ν]
    (j : X → Point)
    (cov : ∀ x z, z ∈ ball (0:ℂ) diskRadius → j (p x z) = m.disks.cover (j x) z)
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (charts : ∀ x, Disk.Chart ν (p x))
    (mp : MeasurePreserving j (Quasi.Surface.area ν) (SheetArea.measure ρ))
    (emb : MeasurableEmbedding j)
    (sys : PeriodDisk.BolzaSystole p)

include cov meas charts mp emb sys in
theorem weak_one (a : Density ρ) (f : Forms ρ)
    (weak : ∀ g : X → ℂ, Reg c ∞ 0 g →
      Moment.dot (Quasi.Surface.area ν) (R c 0 g) (fun x => m.phase (j x) 0 * f (j x)) = 0) :
    f ∈ a.space := by
  let s : Stokes c (Quasi.Surface.area ν) := stokes_scaled_of_charts c charts (ENNReal.ofReal (4*Real.pi)) ENNReal.ofReal_ne_top
  let D := (smoothCanonical c (Quasi.Surface.area ν)).core s
  let k := m.monicFrames c j mp cov
  have up : Module.rank ℝ D.diskTests.toLowering.harmonic ≤ 6 :=
    WeakRank.smooth_systole_bound c meas charts sys s
  apply k.recover_form a meas D up emb f
  let F := fun x => m.phase (j x) 0 * f (j x)
  have mem : MemLp F 2 (Quasi.Surface.area ν) := by
    have mf := (Lp.memLp f).comp_measurePreserving mp
    have ma := m.phase_meas c j cov meas mp.measurable
    apply mf.congr_norm (ma.aestronglyMeasurable.mul mf.aestronglyMeasurable)
    filter_upwards with x
    simp [F,norm_mul,m.unit _ (mem_ball_self one_pos)]
  let u := mem.toLp F
  have e : (u : X → ℂ) =ᵐ[Quasi.Surface.area ν] F := mem.coeFn_toLp
  have w (g : X → ℂ) (h : Reg c ∞ 0 g) :
      (∫ x, star (u x) * R c 0 g x ∂Quasi.Surface.area ν) = 0 := by
    apply Eq.trans _ (weak g h)
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [hx,mul_comm]
  intro i
  have hr := m.scalar_form_reg c j cov i
  have hz := m.scalar_form_low c j cov i
  have ma := Reg.measurable (c:=c) (n:=1) meas
    (show Reg c 0 1 (fun x => m.phase (j x) 0 * rawOmega ρ i (j x)) from
      fun x => (hr x).of_le (by simp))
  obtain ⟨v,hv,h⟩ := weak_product_smooth (μ:=Quasi.Surface.area ν) s _ hr hz ma u w
  refine ⟨v,hv,?_⟩
  filter_upwards [h,e] with x hx ex
  rw [hx,ex]
  rfl

#print axioms Density.dense_of_orthogonal
#print axioms weak_one
end HyperbolicData
end
end Bolza.Geo
