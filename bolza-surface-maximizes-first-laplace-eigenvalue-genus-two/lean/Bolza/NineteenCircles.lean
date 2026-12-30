import NineteenNull
import NineteenMeasure

/-! # Constructing a joined family from its ordinary and exceptional charts -/
namespace Bolza.Quasi.Surface
open MeasureTheory Lens Radial
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {t : Family} {d : ℕ} {ι : Type} [Countable ι]

def Regular (p : X → ℂ → X) (x : ι → X) (y : X) :=
  ∀ j z, p (x j) z = y → ‖z‖^2 ≠ 0.17 ∧ ‖z‖^2 ≠ 0.23

def Join.ofCircles (s : Resolution (area ν) p)
    (sys : PeriodDisk.BolzaSystole p) (charts : ∀ y, Disk.Chart ν (p y))
    (centered : ∀ y, p y 0 = y) (x : ι → X) (u f : Fin d → X → ℝ)
    (meas : ∀ i, AEStronglyMeasurable (u i) (area ν))
    (ordinary : ∀ i y, Regular p x y → DiskGlued t (u i y) (chart p (f i) y))
    (boundary : ∀ i y, ¬ Regular p x y → BoundarySum t (chart p (f i) y)) :
    Join (area ν) p t d := by
  have reg : ∀ᵐ y ∂area ν, Regular p x y :=
    Measure.ae_smul_measure (sys.ae_cutoffs charts x) _
  refine ⟨u,f,?_,fun i => reg.mono (ordinary i),fun i y e => boundary i y (fun k => e (ordinary i y k))⟩
  intro i
  have h : C2 p (f i) := by
    intro y
    by_cases hr : Regular p x y
    · exact (ordinary i y hr).glued.smooth
    exact (boundary i y hr).smooth
  have cf := (s.calculus.intrinsic _ h).1
  have major : Continuous (fun y => |f i y| + |D t|) := cf.abs.add continuous_const
  apply (ltwo major).of_le (meas i)
  filter_upwards [reg] with y hy
  have g := (ordinary i y hy).glued
  obtain ⟨l,raw,val,_⟩ := g.data (AtJet.ofSmooth g.smooth)
  rw [show chart p (f i) y 0 = f i y by simp [chart,Tube.scaled,centered],← raw] at val
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |f i y| + |D t|)]
  have a := abs_sub (f i y) (l.diff t)
  rw [show f i y - l.diff t = u i y by rw [val,add_sub_cancel_right]] at a
  exact a.trans (add_le_add le_rfl (l.patch t).error)

#print axioms Join.ofCircles
end
end Bolza.Quasi.Surface
