import ProjRawLaw
import ProjLaw
import ProjFields
import MomentFiber

/-! # A common phase for all three component families -/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Metric Mirrors Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}

/-- Both scalar symmetry laws are consequences of the six-disk formula. -/
structure GluedLaws (q : Realization ν p charts) : Prop where
  t : Law q.orbit.mirrors (q.trials.t.function q.res) T
  e : Law q.orbit.mirrors (q.trials.e.function q.res) E

abbrev Weights (ν : Measure X) := Fin 3 → Lp ℂ ⊤ (area ν)
def WeightLaw {a : Frame (area ν)} (b : MirrorGerm p a) (w : Weights ν) : Prop :=
  ∀ i, ∀ᵐ x ∂area ν, ∀ j, w j (a.g i x) = star (b.phase i x)^2 *
    (if i = 1 then State.odd i (fun k => w k x) j else star (State.odd i (fun k => w k x) j))

omit [TopologicalSpace X] [T2Space X] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure ν] in
theorem combine {a : Frame (area ν)} (b : MirrorGerm p a)
    (g : Fin 3 → Lp ℂ 2 (area ν)) (h : Fin 2 → Lp ℂ 2 (area ν)) (w : Weights ν)
    (first : ∀ i, ∀ᵐ x ∂area ν, ∀ j, g j (a.g i x) = b.phase i x *
      (if i = 1 then State.vect i (fun k => g k x) j else star (State.vect i (fun k => g k x) j)))
    (pair : ∀ i, ∀ᵐ x ∂area ν, ∀ j, h j (a.g i x) = b.phase i x *
      (if i = 1 then State.extra i (fun k => h k x) j else star (State.extra i (fun k => h k x) j)))
    (weight : WeightLaw b w) (i : Fin 3) :
    ∀ᵐ x ∂area ν, (Fiber.mk (fun j => g j (a.g i x)) (fun j => h j (a.g i x))
      (fun j => w j (a.g i x))).Align
        ((Fiber.mk (fun j => g j x) (fun j => h j x) (fun j => w j x)).transform i) := by
  filter_upwards [first i,pair i,weight i] with x u v z
  refine ⟨b.phase i x,b.unit i x,?_⟩
  by_cases e : i = 1 <;>
    simp only [Fiber.transform,Fiber.conjugate,Fiber.change,e,if_true,if_false,Fiber.mk.injEq] at *
  · exact ⟨funext u,funext v,funext z⟩
  · exact ⟨funext u,funext v,funext z⟩

namespace Patches
variable (a : Patches q) (b : MirrorGerm p q.orbit.mirrors)

theorem raw_covariance (w : Weights ν) (hw : WeightLaw b w) (i : Fin 3) :
    ∀ᵐ x ∂area ν, (Fiber.mk (fun j => a.rawT j (q.orbit.mirrors.g i x))
      (fun j => a.rawE j (q.orbit.mirrors.g i x)) (fun j => w j (q.orbit.mirrors.g i x))).Align
      ((Fiber.mk (fun j => a.rawT j x) (fun j => a.rawE j x) (fun j => w j x)).transform i) := by
  refine combine b a.rawT a.rawE w ?_ ?_ hw i
  · exact b.raw_law q.lengths charts MirrorGerm.t_rows q.trials.t.poly q.trials.lawT
      q.trials.t.raw (fun j => MemLp.coeFn_toLp (q.trials.t.meas j))
      (fun j => q.trials.t.raw_smooth j (a.t j)) a.rawT _ a.rawT_ae
  · exact b.raw_law q.lengths charts MirrorGerm.e_rows q.trials.e.poly q.trials.lawE
      q.trials.e.raw (fun j => MemLp.coeFn_toLp (q.trials.e.meas j))
      (fun j => q.trials.e.raw_smooth j (a.e j)) a.rawE _ a.rawE_ae

theorem true_covariance (c : Tube.Centered p) (l : GluedLaws q)
    (w : Weights ν) (hw : WeightLaw b w) (i : Fin 3) :
    ∀ᵐ x ∂area ν, (Fiber.mk (fun j => a.firstT c b.iso j (q.orbit.mirrors.g i x))
      (fun j => a.gluedE j (q.orbit.mirrors.g i x)) (fun j => w j (q.orbit.mirrors.g i x))).Align
      ((Fiber.mk (fun j => a.firstT c b.iso j x) (fun j => a.gluedE j x) (fun j => w j x)).transform i) :=
  combine b (a.firstT c b.iso) a.gluedE w
    (q.projected_law c b.iso b l.t (a.first_meas c b.iso)) (q.auxiliary_law b l.e a.pair_meas) hw i

#print axioms raw_covariance
#print axioms true_covariance
end Patches
end
end Bolza.Quasi.Surface
