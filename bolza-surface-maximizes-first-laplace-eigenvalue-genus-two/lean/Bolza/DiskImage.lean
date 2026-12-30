import DiskTotal
import DiskRotation

/-! The rotation relating two centered universal covers preserves the
area of any Borel set in an embedded patch. Take the preimage in the
patch, where no multiplicity factor occurs. -/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve GeoProducts Metric Set DiskCharts
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
variable {ρ : Point → ℝ} (m : HyperbolicData ρ)

private theorem inside {a : ℂ} (ha : ‖a‖ = 1) {s : Set ℂ} (h : s ⊆ PeriodDisk.patch) :
    (fun z => a * z) '' s ⊆ PeriodDisk.patch := by
  rintro _ ⟨z,hz,rfl⟩
  simpa [PeriodDisk.patch,mem_closedBall,dist_zero_right,norm_mul,ha] using h hz

theorem image (g : Point ≃ Point) (hg : Biholomorphic g) (x : Point)
    {s : Set Point} (hs : MeasurableSet s) (h : s ⊆ m.cover x '' PeriodDisk.patch) :
    SheetArea.measure ρ (g '' s) = SheetArea.measure ρ s := by
  let t := PeriodDisk.patch ∩ (m.extend x ⁻¹' s)
  have mt : MeasurableSet t := PeriodDisk.patch_measurable.inter (m.measurable x hs)
  have kt : t ⊆ PeriodDisk.patch := inter_subset_left
  have eq : m.cover x '' t = s := by
    ext p
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [← m.interior x (PeriodDisk.patch_small hz.1)]
      exact hz.2
    · intro hp
      obtain ⟨z,hz,rfl⟩ := h hp
      exact ⟨z,⟨hz,by rw [mem_preimage,m.interior x (PeriodDisk.patch_small hz)]; exact hp⟩,rfl⟩
  obtain ⟨a,ha,rot⟩ := m.rotations g hg x
  have eq' : m.cover (g x) '' ((fun z => a * z) '' t) = g '' s := by
    rw [image_image,← eq,image_image]
    exact image_congr fun z hz => (rot z (PeriodDisk.patch_small (kt hz))).symm
  have local_area (p : Point) (u : Set ℂ) (mu : MeasurableSet u) (ku : u ⊆ PeriodDisk.patch) :=
    m.area p u mu (ku.trans PeriodDisk.patch_small) ((m.systole.embedded p).mono ku)
  calc
    _ = ∫⁻ z in (fun z => a * z) '' t, PeriodDisk.areaDensity z := by
      rw [← eq']
      exact local_area _ _ (measurableSet_rotate ha mt) (inside ha kt)
    _ = ∫⁻ z in t, PeriodDisk.areaDensity z := rotate_area ha t
    _ = _ := (local_area x t mt kt).symm.trans (congrArg (SheetArea.measure ρ) eq)

#print axioms image
end
end Bolza.Geo.HyperbolicData
