import TwentyPair
import TwentyMatch
import NineteenNull

/-! # Avoiding the two cutoff circles

Each word chart preserves the norm after recentering. Thus a single
null set on the surface excludes both cutoff circles for all six
disks. Pulling it back through each triangle chart leaves almost
every point in a neighborhood where all active cutoffs are uncapped. -/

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

def Clean (y : X) : Prop :=
  ∀ j, y ∈ q.disk j '' Window.innerDisk →
    ‖q.point j y‖^2 < 0.23 ∧ ‖q.point j y‖^2 ≠ 0.17

theorem clean (k : Fin 96) :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, q.Clean (q.grid.chart k z) := by
  let C : Triangle.Plane → X := q.grid.chart k
  have ch : MeasurePreserving C (Triangle.area Triangle.P Triangle.Q)
      ((Surface.area ν).restrict (q.grid.tile k)) := q.grid.maps k
  have full : ∀ᵐ y ∂(Surface.area ν).restrict (q.grid.tile k), q.Clean y := by
    apply ae_restrict_of_ae
    apply Measure.ae_smul_measure
    filter_upwards [q.lengths.ae_cutoffs charts
      (fun j => q.mirrors.act (Flag.head j) q.center)] with y hy
    rintro j ⟨z,hz,rfl⟩
    have b := Window.mem_inner.mp hz
    obtain ⟨A,ha⟩ := Frame.local_word (f:=q.mirrors) q.lift centered (Flag.head j) q.center
    have ne := hy j (A z) (ha z (by nlinarith only [b])).symm
    rw [A.norm_map] at ne
    rw [point,Window.recover _ (q.disk_inj j) (by linarith only [b] : ‖z‖^2 ≤ 0.41)]
    exact ⟨lt_of_le_of_ne b ne.2,ne.1⟩
  rw [← ch.map_eq] at full
  exact ae_of_ae_map ch.measurable.aemeasurable full

omit [T2Space X] in
theorem cap_germ {y : X} {j : Fin 6} (c : q.Clean y)
    (a : y ∈ q.disk j '' Window.innerDisk) :
    ∀ᶠ w in 𝓝 (0:ℂ), let x := Tube.scaled p y w
      q.term j x = Radial.weight (q.point j x) := by
  have h := (c j a).1
  obtain ⟨z,hz,rfl⟩ := a
  have b := Window.mem_inner.mp hz
  rw [point,Window.recover _ (q.disk_inj j) (by linarith only [b] : ‖z‖^2 ≤ 0.41)] at h
  have d := Frame.local_word (f:=q.mirrors) q.lift centered (Flag.head j)
  obtain ⟨Z,⟨mapZ⟩,r⟩ := d.inverse_germ centered q.center z (by linarith only [b])
  have rad : ∀ᶠ w in 𝓝 (0:ℂ), ‖Z w‖^2 < 0.23 :=
    mapZ.radial.1.continuousAt (gt_mem_nhds (by rw [mapZ.center]; exact h))
  filter_upwards [r,rad] with w hw hr
  have e : q.disk j (Z w) = Tube.scaled p (q.disk j z) w := hw.1
  have low : (‖Z w‖^2-0.17)/0.06 ≤ 1 :=
    (div_le_iff₀ (by norm_num)).mpr (by linarith only [hr])
  dsimp only
  rw [← e,term,point,Window.recover _ (q.disk_inj j) hw.2.le,capped,min_eq_right low]
  rfl

#print axioms clean
#print axioms cap_germ
end
end Bolza.Quasi.Surface.Layout
