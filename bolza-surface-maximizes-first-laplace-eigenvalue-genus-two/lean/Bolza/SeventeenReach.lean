import SeventeenDeck
import SeventeenShift
import SeventeenCompact

/-! # Re-centering all pairs over one compact part of a single disk

Every displacement can be represented by a pair whose first member
is in a fixed compact subset K. The first step moves the initial
lift to zero. The second moves zero to a representative in K. -/
namespace Bolza.Tube
open Set Metric Filter Topology PeriodDisk
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

abbrev unitDisk := ball (0:ℂ) 1
variable {X : Type} {p : X → ℂ → X}

theorem ChangeCenter.centered (m : ChangeCenter p) {D : ℝ} (h : D ∈ displacements p) :
    ∃ (y : X) (b : ℂ), b ∈ unitDisk ∧ b ≠ 0 ∧ p y b = y ∧ D = coshDist 0 b := by
  obtain ⟨x,z,w,hz,hw,ne,eq,rfl⟩ := h
  obtain ⟨r,hr,move⟩ := m x z hz
  refine ⟨p x z,shift z r w,shift_ball hz hr hw,?_,(move w hw).trans eq.symm,
    (shift_dist hz hr hw).symm⟩
  intro e
  exact ne ((shift_bij hz hr).injOn hz hw ((shift_zero z r).trans e.symm))

theorem ChangeCenter.represent (m : ChangeCenter p) (x : X) {K : Set ℂ}
    (sub : K ⊆ unitDisk) (rep : ∀ y, ∃ z ∈ K, p x z = y)
    {D : ℝ} (h : D ∈ displacements p) :
    ∃ z ∈ K, ∃ w ∈ unitDisk, z ≠ w ∧ p x z = p x w ∧ D = coshDist z w := by
  obtain ⟨y,b,hb,ne,eq,dist⟩ := m.centered h
  obtain ⟨z,hz,rfl⟩ := rep y
  obtain ⟨r,hr,move⟩ := m x z (sub hz)
  obtain ⟨w,hw,h⟩ := (shift_bij (sub hz) hr).surjOn hb
  refine ⟨z,hz,w,hw,?_,?_,?_⟩
  · rintro rfl
    exact ne (h.symm.trans (shift_zero z r))
  · rw [← h] at eq
    exact eq.symm.trans (move w hw)
  · rw [dist,← h, shift_dist (sub hz) hr hw]

variable [TopologicalSpace X]

theorem ChangeCenter.locally_injective (m : ChangeCenter p) (op : Plane.OpenDisks p)
    (x : X) (z : ℂ) (hz : z ∈ unitDisk) : ∃ s ∈ 𝓝 z, InjOn (p x) s := by
  obtain ⟨r,hr,h⟩ := m x z hz
  obtain ⟨e,he,ep⟩ := op (p x z)
  have eq (w : ℂ) (hw : w ∈ unitDisk) : e (shift z r w) = p x w := by
    rw [ep]; exact h w hw
  have ct := (shift_cont hz hr).continuousAt (isOpen_ball.mem_nhds hz)
  refine ⟨unitDisk ∩ (shift z r ⁻¹' e.source),
    inter_mem (isOpen_ball.mem_nhds hz) (ct (e.open_source.mem_nhds ?_)),?_⟩
  · rwa [shift_zero]
  · intro u hu v hv h'
    exact (shift_bij hz hr).injOn hu.1 hv.1 (e.injOn hu.2 hv.2
      ((eq u hu.1).trans (h'.trans (eq v hv.1).symm)))

theorem ChangeCenter.open_at (m : ChangeCenter p) (op : Plane.OpenDisks p)
    (center : ∀ x, p x 0 = x) (x : X) (z : ℂ) (hz : z ∈ unitDisk)
    (V : Set ℂ) (hV : V ∈ 𝓝 z) : p x '' V ∈ 𝓝 (p x z) := by
  obtain ⟨r,hr,h⟩ := m x z hz
  obtain ⟨e,he,ep⟩ := op (p x z)
  have n := e.image_mem_nhds he (shift_open hz hr V hV)
  rw [ep,center] at n
  apply mem_of_superset n
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  exact ⟨w,hw.1,(h w hw.2).symm⟩

end
end Bolza.Tube
