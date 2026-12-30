import ULocal
import RSurject

/-! Project the homogeneous lift to a continuous open map on the disk.
Its extension outside the disk is only used for the measure formulas. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical ComplexColumn _root_.Metric
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 29000

namespace Uniformizer
variable (u : Uniformizer)

def mapDisk (z : ℂ) : KleinCurve :=
  if hz : ‖z‖ < 1 then ofCone (u.F z) (u.valid z hz)
  else ofCone (u.F 0) (u.valid 0 (by simp))

theorem map_in {z : ℂ} (hz : ‖z‖ < 1) :
    u.mapDisk z = ofCone (u.F z) (u.valid z hz) := dif_pos hz

theorem eq_iff {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    u.mapDisk x = u.mapDisk y ↔ SamePoint (u.F x) (u.F y) := by
  rw [u.map_in hx,u.map_in hy,ofCone_eq]

theorem map_cont : ContinuousOn u.mapDisk (ball 0 1) := by
  let D := ball (0:ℂ) 1
  have n (z : D) : ‖(z:ℂ)‖ < 1 := by simpa only [D,mem_ball,dist_zero_right] using z.property
  apply continuousOn_iff_continuous_restrict.mpr
  have e : D.restrict u.mapDisk = fun z : D => ofCone (u.F z) (u.valid _ (n z)) :=
    funext fun z => u.map_in (n z)
  rw [e]
  exact continuous_ofCone (f:=fun z : D => u.F z)
    (fun i => continuousOn_iff_continuous_restrict.mp (u.hol i).continuousOn) _

theorem open_image (V : Set ℂ) (o : IsOpen V) (s : V ⊆ ball 0 1) :
    IsOpen (u.mapDisk '' V) := by
  apply chart_open
  rintro _ ⟨x,hx,rfl⟩
  have h : ‖x‖ < 1 := by simpa only [mem_ball,dist_zero_right] using s hx
  let f : Motion := ⟨x,1,h,norm_one⟩
  have hz : ‖(0:ℂ)‖ < 1 := by simp
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := by simp
  refine ⟨u.chart f true,fun i =>
    (u.chart_hol f true i).analyticAt (isOpen_ball.mem_nhds h0),
    u.chart_regular f true hz,⟨u.chart_valid f true hz,?_⟩,?_⟩
  · apply Subtype.ext
    rw [u.map_in h]
    change projector (u.chart f true 0) = projector (u.F x)
    rw [u.chart_zero,direct_triple]
  · have e : f.atZ 0 ∈ V := by rw [f.zero]; exact hx
    filter_upwards [isOpen_ball.mem_nhds h0,
      (f.jac hz).continuousAt.preimage_mem_nhds (o.mem_nhds e)] with z hz' v
    have n : ‖z‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hz'
    refine ⟨u.chart_valid f true n,f.atZ z,v,?_⟩
    rw [u.map_in (f.maps n)]
    rfl

theorem positive (area : Measure KleinCurve) [IsFiniteMeasure area]
    (local_area : ∀ (f : Motion) (b : Bool),
      PatchLaw area (fun z => u.mapDisk (f.atZ (direct b z))))
    {x : ℂ} (hx : ‖x‖ < 1) (V : Set KleinCurve) (o : IsOpen V) (m : u.mapDisk x ∈ V) :
    area V ≠ 0 := by
  let f : Motion := ⟨x,1,hx,norm_one⟩
  refine (local_area f true).positive ?_ V o ?_
  · change ContinuousOn (u.mapDisk ∘ f.atZ) (ball 0 1)
    apply u.map_cont.comp
    · intro z hz
      exact (f.jac (by simpa only [mem_ball,dist_zero_right] using hz)).continuousAt.continuousWithinAt
    · intro z hz
      simp only [mem_ball,dist_zero_right] at *
      exact f.maps hz
  · change u.mapDisk (f.atZ 0) ∈ V
    rw [f.zero]
    exact m

#print axioms eq_iff
#print axioms map_cont
#print axioms open_image
#print axioms positive
end Uniformizer
end
end Klein.Stability.Tiles.Triangulation
