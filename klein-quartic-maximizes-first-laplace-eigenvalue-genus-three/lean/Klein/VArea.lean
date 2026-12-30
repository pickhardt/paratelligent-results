import VJac
import VPolar

/-! The local area formula for a single disk map supplies every
signed, recentered patch law in the spectral comparison. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory _root_.Metric
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 30000

def LocalArea (p : ℂ → KleinCurve) (ρ : Measure KleinCurve) :=
  ∀ x : ℂ, ‖x‖ < 1 → ∃ U : Set ℂ, IsOpen U ∧ x ∈ U ∧ U ⊆ ball (0:ℂ) 1 ∧
    ∀ E : Set ℂ, IsCompact E → E ⊆ U → ρ (p '' E) = hypArea E

theorem LocalArea.charts {p : ℂ → KleinCurve} {ρ : Measure KleinCurve}
    (h : LocalArea p ρ) (u : Uniformizer)
    (e : ∀ z : ℂ, ‖z‖ < 1 → u.mapDisk z = p z) (f : Motion) (b : Bool) :
    PatchLaw ρ (fun z => u.mapDisk (f.atZ (direct b z))) := by
  let g := fun z => f.atZ (direct b z)
  have small (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 0.753) : ‖z‖ < 1 := by
    rw [mem_closedBall,dist_zero_right] at hz
    exact hz.trans_lt (by norm_num)
  intro z hz
  have n : ‖g z‖ < 1 := f.maps (by rw [direct_norm]; exact small z hz)
  obtain ⟨U,o,m,s,q⟩ := h _ n
  have cont : ContinuousAt g z := (f.signed_diff b (small z hz)).continuousAt
  obtain ⟨V,sub,op,inV⟩ := _root_.mem_nhds_iff.mp (cont.preimage_mem_nhds (o.mem_nhds m))
  refine ⟨V,op,inV,?_⟩
  intro E hc hV d
  have ins : ∀ w ∈ E, ‖w‖ < 1 := fun w hw => small w (d hw)
  have inU : g '' E ⊆ U := Set.image_subset_iff.mpr (hV.trans sub)
  have cp : IsCompact (g '' E) := hc.image_of_continuousOn fun w hw =>
    (f.signed_diff b (ins w hw)).continuousAt.continuousWithinAt
  have im : (fun z => u.mapDisk (f.atZ (direct b z))) '' E = p '' (g '' E) := by
    rw [Set.image_image]
    apply Set.image_congr
    intro w hw
    exact e (g w) (by simpa [mem_ball] using s (sub (hV hw)))
  rw [im,q _ cp inU,area_motion f b E hc ins,euclid_area E hc d]
  rfl

#print axioms LocalArea.charts
end
end Klein.Stability.Tiles.Triangulation

