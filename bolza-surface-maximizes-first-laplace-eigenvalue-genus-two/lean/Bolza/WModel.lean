import WBound
import WNorm
import WEquivariance
import WActionPhase
import ProjResult

/-! # From the uncorrected triple to harmonic weights

The corrected fields are fixed by orthogonal projection. The local
blends only witness the estimates and may be chosen independently for
each component. No transformation rule for a blend is required. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
def coefficient (w : Weights ν) (i : Fin 3) := Weight.undivide Cub.actual.q (w i)

def factor (b : MirrorGerm p q.orbit.mirrors) (i : Fin 3) (x : X) := star (b.phase i x)^2

omit [CompactSpace X] in
theorem factor_norm (b : MirrorGerm p q.orbit.mirrors) (i : Fin 3) (x : X) :
    ‖factor (q:=q) b i x‖ = 1 := by rw [factor,norm_pow,norm_star,b.unit,one_pow]

def Stable (b : MirrorGerm p q.orbit.mirrors) (d : Weight.Operator (area ν)) : Prop :=
  ∀ i (hm : AEStronglyMeasurable (factor (q:=q) b i) (area ν)) u,
    Weight.twist (q.orbit.mirrors.g i) (q.orbit.mirrors.mp i) (factor (q:=q) b i)
      hm (factor_norm (q:=q) b i) i u ∈ d.harmonic ↔ u ∈ d.harmonic

structure Quadratics (q : Realization ν p charts) (b : MirrorGerm p q.orbit.mirrors) where
  raw : Weights ν
  base : SectorWeights q raw
  law : WeightLaw b raw
  d : Weight.Operator (area ν)
  phase : X → ℂ → ℂ
  unit : ∀ x z, ‖phase x z‖ = 1
  regular : Weight.Regular d p phase
  stable : Stable (q:=q) b d
  localData : ∀ i, Weight.Nearby p phase (coefficient raw i)
  blend : ∀ i, Weight.Blend d (coefficient raw i)

namespace Quadratics
variable (m : Quadratics q b)

def v (i : Fin 3) := Weight.projectUnit m.d (coefficient m.raw i)

def bound (i : Fin 3) : Weight.Bounded Cub.actual.q (m.raw i) (m.v i) :=
  Weight.bounded charts q.lengths.embedded m.unit m.regular Cub.actual.norms.2.2.1 (m.raw i)
    (weight_unit q b m.raw m.base m.law i) (weight_sup q b m.raw m.base m.law i)
    (m.localData i) (m.blend i)

def corrected : Weights ν := fun i => (m.bound i).field

omit [CompactSpace X] in
private theorem scale_move (i j : Fin 3) (v : Fin 3 → ℂ) (r : ℝ) :
    Weight.move i (fun k => r • v k) j = r • Weight.move i v j := by
  fin_cases i <;> fin_cases j <;> simp [Weight.move,Weight.axes,Complex.real_smul]

omit [CompactSpace X] in
theorem raw_law (i : Fin 3) :
    ∀ᵐ x ∂area ν, ∀ j, coefficient m.raw j (q.orbit.mirrors.g i x) =
      factor (q:=q) b i x * Weight.move i (fun k => coefficient m.raw k x) j := by
  have r : ∀ᵐ x ∂area ν, ∀ j, coefficient m.raw j x = Cub.actual.q • (m.raw j x) :=
    ae_all_iff.mpr (fun j => Weight.undivide_ae _ _)
  filter_upwards [m.law i,r,(q.orbit.mirrors.mp i).quasiMeasurePreserving.ae r] with x t h k
  intro j
  have e : m.raw j (q.orbit.mirrors.g i x) =
      factor (q:=q) b i x * Weight.move i (fun l => m.raw l x) j := t j
  rw [k j, e,← mul_smul_comm,funext h,scale_move]

end Quadratics
end
end Bolza.Quasi.Surface
