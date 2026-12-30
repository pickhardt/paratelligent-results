import TwentyPatch
import TwentyFields
import TwentySix

/-! # A normalized sum over six disks

At every point one of the six weights is exactly one. Other weights
are nonnegative, so the denominator is uniformly bounded away from zero. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15500
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

def disk (j : Fin 6) := q.mirrors.act (Flag.head j) ∘ p q.center
def point (j : Fin 6) := Window.coord (q.disk j)
def mass (y : X) := ∑ j, capped (‖q.point j y‖^2)
def blend (t : Family) (e : Fin 6 → Axes) (y : X) :=
  (∑ j, capped (‖q.point j y‖^2) * (e j).raw t (q.point j y)) / q.mass y

omit [T2Space X] in
theorem disk_inj (j : Fin 6) : Set.InjOn (q.disk j) PeriodDisk.patch := by
  intro z hz w hw h
  exact q.lengths.embedded q.center hz hw ((Frame.inj_word q.mirrors (Flag.head j)) h)

theorem mass_ge (y : X) : 1 ≤ q.mass y := by
  obtain ⟨j,z,hz,rfl⟩ := six (f:=q.mirrors) q.lift centered charts y
  change 1 ≤ ∑ i, capped (‖q.point i (q.disk j z)‖^2)
  apply le_trans _ (Finset.single_le_sum (f:=fun i => capped (‖q.point i (q.disk j z)‖^2))
    (fun _ _ => cap_nonneg _) (Finset.mem_univ j))
  change 1 ≤ capped (‖q.point j (q.disk j z)‖^2)
  rw [point,Window.recover _ (q.disk_inj j) (by linarith only [hz] : ‖z‖^2 ≤ 0.41),cap_low hz]

def Germ (y : X) (j : Fin 6) (Z : ℂ → ℂ) : Prop :=
  Nonempty (DiskMap Z (Z 0)) ∧
  ∀ᶠ w in 𝓝 (0:ℂ), q.point j (Tube.scaled p y w) = Z w ∨
    capped (‖q.point j (Tube.scaled p y w)‖^2) = 0 ∧ capped (‖Z w‖^2) = 0

theorem boundary_of_germs (t : Family) (e : Fin 6 → Axes) (y : X)
    (a : ∀ j, ∃ Z, q.Germ y j Z) :
    BoundarySum t (chart p (q.blend t e) y) := by
  choose Z h using a
  have H : ∀ᶠ w in 𝓝 (0:ℂ),
      q.mass (Tube.scaled p y w) = ∑ j, capped (‖Z j w‖^2) := by
    filter_upwards [eventually_all.mpr (fun j => (h j).2)] with w hw
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases hw j with b|⟨b,c⟩
    · rw [b]
    · exact b.trans c.symm
  refine ⟨6,Z,e,fun j => (h j).1,?_,?_⟩
  · rw [← H.self_of_nhds]
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one (q.mass_ge _))
  · filter_upwards [H,eventually_all.mpr (fun j => (h j).2)] with w hw a'
    rw [chart,blend,hw]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases a' j with b|⟨b,c⟩
    · rw [b]
    · rw [b,c,zero_mul,zero_mul]

#print axioms mass_ge
#print axioms boundary_of_germs
end
end Bolza.Quasi.Surface.Layout
