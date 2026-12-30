import RRecenter
import RArea
import QPlane

/-! The projective disk data, including seam compatibility and the
action by projective maps, are consequences of a disk selection and
the area comparison on faces. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ}
open _root_.Metric
namespace Selection
variable {r : Layout a} (s : Selection r)

def localLift (x : S) := r.cover.disk.chart (r.frame x) (a.light x)

theorem path (x : S) {t : ℝ} (ht : ‖(t:ℂ)‖ < 1) :
    facePath s.disks (localLift (r:=r)) x t = r.image x t := by
  change orientTriple (a.light x) (r.cover.disk.chart (r.frame x) (a.light x) t) = _
  rw [Uniformizer.chart,orient_twice,r.frame_site x ht]
  rfl

theorem at_center (x : S) : facePath s.disks (localLift (r:=r)) x 0 = r.point x := by
  rw [s.path x (by simp),Complex.ofReal_zero]
  rfl

theorem change (x : S) (z : ℂ) (hz : ‖z‖ < 1) : ∀ᶠ t in 𝓝 (0:ℝ),
    SamePoint (orientTriple (s.disks.orientation x)
      (facePath s.disks (localLift (r:=r)) (s.disks.pt x z) t))
      (localLift (r:=r) x (diskChange z (s.turn x z) t)) := by
  have small : ∀ᶠ (t : ℝ) in 𝓝 (0:ℝ), ‖(t:ℂ)‖ < 1 :=
    (Complex.continuous_ofReal.norm.continuousAt (x:=(0:ℝ))).eventually (gt_mem_nhds (by simp))
  filter_upwards [small] with t ht
  obtain ⟨u,e⟩ := s.turn_good x hz
  rw [s.path _ ht,localLift,Uniformizer.chart,r.frame_site x (disk_inside hz u ht)]
  exact (e t ht).turn (a.light x)

variable [CompactSpace S] (h : r.Fundamental)

def quartic : Disks s.disks where
  P := localLift (r:=r)
  hol x := r.cover.disk.chart_hol (r.frame x) (a.light x)
  nonzero x _ hz := (r.cover.disk.chart_valid (r.frame x) (a.light x)
    (by simpa only [mem_ball,dist_zero_right] using hz)).1
  equation x _ hz := (r.cover.disk.chart_valid (r.frame x) (a.light x)
    (by simpa only [mem_ball,dist_zero_right] using hz)).2
  immersed x _ hz := r.cover.disk.chart_regular (r.frame x) (a.light x)
    (by simpa only [mem_ball,dist_zero_right] using hz)
  point := r.cover.disk.chart_point r.frame a.light r.origin_continuous r.light_continuous
  tangent := r.cover.disk.chart_tangent r.frame a.light r.origin_continuous r.phase_continuous
    r.light_continuous
  orientation := r.light_continuous
  onto p n k := by
    obtain ⟨x,e⟩ := r.onto h (ofCone p ⟨n,k⟩)
    refine ⟨x,?_⟩
    change SamePoint (facePath s.disks (localLift (r:=r)) x 0) p
    rw [s.at_center]
    exact (ofCone_eq (r.point_valid x) ⟨n,k⟩).mp e
  turn := s.turn
  phase _ _ _ := rfl
  transition := s.change

theorem marked : MarkedDisks a (s.quartic h) :=
  ⟨rfl,r.motion,s.natural_move,s.turn_move⟩

variable [T2Space S] [BorelSpace S] (A : FaceArea a r.proj)
include A in
theorem ordinary : ∀ᵐ x ∂μ, Ordinary (s.quartic h) x := by
  filter_upwards [A.singleton r.proj_cont (r.onto h)] with x hx
  intro y e
  apply hx y
  apply (r.project y x).mpr
  rw [←s.at_center,←s.at_center]
  exact e

def plane (frame : FrameLaws a slides) : Plane a := by
  let b := s.quartic h
  have dense := b.dense_of_ae (s.ordinary h A)
  have seam := b.join dense
  exact ⟨frame,s.disks,rfl,b,(s.marked h).sides seam,b.interior dense,seam⟩

#print axioms quartic
#print axioms plane
end Selection
end
end Klein.Stability.Tiles.Triangulation
