import WActionJet
import WModel

/-! # Generator invariance from pullbacks of test forms

A generator pulls an adjoint value back to another adjoint value.
Orthogonality gives one inclusion for the weak kernel. Finite
dimension gives equality. No generator identities for the projected
fields enter the argument. -/
namespace Bolza.Lowering
open MeasureTheory Filter Topology Quasi Quasi.Surface
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 19000

theorem invariant_of_core {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (d : Lowering E F) (T : E ≃ₗᵢ[ℝ] E)
    (dim : 0 < Module.finrank ℝ d.harmonic)
    (core : ∀ t : d.tests, ∃ v : d.tests, d.adj v = T (d.adj t)) (u : E) :
    T u ∈ d.harmonic ↔ u ∈ d.harmonic := by
  letI : Module.Finite ℝ d.harmonic := Module.finite_of_finrank_pos dim
  have sub : d.harmonic.map T.symm.toLinearEquiv.toLinearMap ≤ d.harmonic := by
    rintro _ ⟨y,hy,rfl⟩
    change T.symm y ∈ d.harmonic
    rw [harmonic,Submodule.mem_orthogonal']
    rintro _ ⟨t,rfl⟩
    obtain ⟨v,hv⟩ := core t
    rw [← T.inner_map_map,T.apply_symm_apply,← hv]
    exact (Submodule.mem_orthogonal' _ _).mp hy _ (LinearMap.mem_range_self d.adj v)
  have e := Submodule.eq_of_le_of_finrank_eq sub (T.symm.toLinearEquiv.finrank_map_eq _)
  constructor
  · intro h
    exact sub ⟨_,h,T.symm_apply_apply u⟩
  · intro h
    rw [← e] at h
    obtain ⟨y,hy,rfl⟩ := h
    change T (T.symm y) ∈ d.harmonic
    rwa [T.apply_symm_apply]

namespace DiskTests
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℂ → X}
    {a : Mirrors.Frame μ} (s : DiskTests μ) (b : MirrorGerm p a)

/-- Pullback of a weight-one test stays in the common test domain. -/
def Pulls : Prop :=
  ∀ (i : Fin 3) (t : s.tests), ∃ v : s.tests, ∀ᵐ x ∂μ,
    s.chart v x =ᶠ[𝓝 0] testPull i (b.A i x) (s.chart t (a.g i x))

theorem pull_adj (closed : s.Pulls b)
    (i : Fin 3) (hm : AEStronglyMeasurable (fun x => star (b.phase i x)^2) μ)
    (hu : ∀ x, ‖star (b.phase i x)^2‖ = 1)
    (t : s.tests) : ∃ v : s.tests,
      s.adj v = Weight.twist (a.g i) (a.mp i) _ hm hu i (s.adj t) := by
  obtain ⟨v,hv⟩ := closed i t
  refine ⟨v,?_⟩
  apply Lp.ext
  filter_upwards [hv,s.adjValue_ae v,
    Weight.twist_ae (a.g i) (a.mp i) _ hm hu i (s.adjValue t),
    (a.mp i).quasiMeasurePreserving.ae (s.adjValue_ae t),
    (a.mp i).quasiMeasurePreserving.ae (s.smooth t)] with x e hv' tr ht h
  change s.adjValue v x = Weight.twist (a.g i) (a.mp i) _ hm hu i (s.adjValue t) x
  rw [hv',tr,ht]
  simp only [MirrorGerm.phase,star_star]
  exact raised_pull i _ (b.orient i x) (h.1.differentiableAt (by norm_num)) e

variable [TopologicalSpace X] [T2Space X] [BorelSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν]
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}

theorem stable (tests : DiskTests (area ν)) (frame : MirrorGerm p q.orbit.mirrors)
    (closed : tests.Pulls frame)
    (rank : Module.finrank ℝ tests.toLowering.harmonic = 6) :
    Stable (q:=q) frame tests.toLowering := by
  intro i hm u
  apply invariant_of_core _ _ (by rw [rank]; norm_num)
  exact tests.pull_adj frame closed i hm (factor_norm (q:=q) frame i)

#print axioms pull_adj
#print axioms stable
end DiskTests
end
end Bolza.Lowering
