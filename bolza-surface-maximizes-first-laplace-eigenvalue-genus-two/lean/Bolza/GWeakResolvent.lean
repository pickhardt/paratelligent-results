import GWeakContinuous
import WResolvent
import WPointDisk

/-! # Identifying the continuous resolvent on the marked surface

The graph of the weak derivative and a continuous representative for
scalar solutions determine the resolvent used in the mass pairing.
Graph symmetry gives invariance under each generator.
-/
namespace Bolza.Quasi.Surface.Resolvent
open MeasureTheory Green
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000

variable {X L : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    (c : Tube.Centered p) (D : WeakGraph (Lp ℝ 2 (area ν)) L)
    (data : D.Domain)
    (inv : ∀ i, ∃ V : L ≃ₗᵢ[ℝ] L, ∀ v : Lp ℝ 2 (area ν) × L,
      (q.orbit.mirrors.pull i v.1,V v.2) ∈ D.space ↔ v ∈ D.space)

local notation "j" => ContinuousMap.toLp 2 (area ν) ℝ

def ofGraph : Resolvent q := by
  letI : ν.IsOpenPosMeasure := Disk.open_pos_from_charts charts c.center q.lengths.embedded
  letI : (area ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν
    (by positivity : ENNReal.ofReal (4 * Real.pi) ≠ 0)
  refine ⟨data.resolvent,data.one,data.positive,data.selfAdjoint,?_⟩
  intro f i hf
  obtain ⟨V,act⟩ := inv i
  have fixed : q.orbit.mirrors.pull i (j f) = j f := by
    have k := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (area ν) f
    apply Lp.ext
    filter_upwards [q.orbit.mirrors.pull_ae i (j f),k,
      (q.orbit.mirrors.mp i).quasiMeasurePreserving.ae k,hf] with x e a b d
    exact e.trans (b.trans (d.trans a.symm))
  have h := data.invariant _ V act f fixed
  have t := q.orbit.mirrors.pull_ae i (j (data.resolvent f))
  rw [h] at t
  have k := ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (area ν) (data.resolvent f)
  filter_upwards [t,k,(q.orbit.mirrors.mp i).quasiMeasurePreserving.ae k] with x e a b
  exact b.symm.trans (e.symm.trans a)

theorem ofGraph_apply (f : C(X,ℝ)) :
    j ((ofGraph (q:=q) c D data inv).apply f) = (2:ℝ) • (D.solve (j f,0)).1 := by
  letI : ν.IsOpenPosMeasure := Disk.open_pos_from_charts charts c.center q.lengths.embedded
  letI : (area ν).IsOpenPosMeasure := Measure.isOpenPosMeasure_smul ν
    (by positivity : ENNReal.ofReal (4 * Real.pi) ≠ 0)
  exact data.resolvent_eq f

#print axioms ofGraph
#print axioms ofGraph_apply
end
end Bolza.Quasi.Surface.Resolvent
