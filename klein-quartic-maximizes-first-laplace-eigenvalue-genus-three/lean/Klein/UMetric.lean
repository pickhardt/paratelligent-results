import UDomain
import UMapping
import UMass
import USeparate

/-! A periodic projective immersion has open image. Compactness of the
cut surface closes this image. Local area bounds then apply face by face,
without any prior assertion about the fibers of the map. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000
open Hurwitz DeckFrame _root_.Metric ComplexTest
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g}

/-- The period condition has only one direction. -/
structure MetricCover where
  disk : Uniformizer
  invariant : ∀ x y, ‖x‖ < 1 → ‖y‖ < 1 → Related gamma x y → disk.mapDisk x = disk.mapDisk y
  area : Measure KleinCurve
  [finite : IsFiniteMeasure area]
  mass : area.real Set.univ = 8 * Real.pi
  local_area : ∀ f : Motion, ∀ b : Bool, PatchLaw area (fun z => disk.mapDisk (f.atZ (direct b z)))

attribute [local instance] MetricCover.finite

namespace MetricCover
variable (u : MetricCover) (c : Cut a sector)

def imageOf (a : Triangulation H μ ν g) (x : S) := u.disk.mapDisk (a.node x)

include c

theorem image_cont : Continuous (u.imageOf a) :=
  u.disk.map_cont.comp_continuous c.node_cont (fun x => by simpa [mem_ball] using a.node_in x)

theorem onto [CompactSpace S] : Function.Surjective (u.imageOf a) := by
  have e : Set.range (u.imageOf a) = u.disk.mapDisk '' ball 0 1 := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨a.node x,by simpa [mem_ball] using a.node_in x,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      have hx' : ‖x‖ < 1 := by simpa [mem_ball] using hx
      obtain ⟨y,hy⟩ := c.full hx'
      exact ⟨y,u.invariant _ _ (a.node_in y) hx' hy⟩
  have h : IsClopen (Set.range (u.imageOf a)) :=
    ⟨(isCompact_range (u.image_cont c)).isClosed,by rw [e]; exact u.disk.open_image _ isOpen_ball (Set.Subset.refl _)⟩
  obtain ⟨x,_⟩ := c.full (z:=0) (by simp)
  exact Set.range_eq_univ.mp (Components.whole h ⟨_,x,rfl⟩)

variable [CompactSpace S] [T2Space S] [BorelSpace S]

theorem one_face (i : Symmetry.G) (E : Set S) (h : IsCompact E) (l : ∀ x ∈ E, a.label x = i) :
    u.area (u.imageOf a '' E) ≤ μ E := by
  let b := (item i).sign
  let f := (lifts i).comp (Layout.turned Hurwitz.shift b)
  let p := fun z => u.disk.mapDisk (f.atZ (direct b z))
  have eq (z : ℂ) (hz : ‖z‖ < 1) : p z = u.disk.mapDisk (place i z) := by
    rw [as_motion i hz]
  have cf : ContinuousOn p (ball 0 1) := by
    refine (u.disk.map_cont.comp (place_cont i) ?_).congr ?_
    · intro z hz
      simpa [mem_ball] using place_in i (z:=z) (by simpa [mem_ball] using hz)
    · exact fun z hz => eq z (by simpa [mem_ball] using hz)
  have same : u.imageOf a '' E = p '' (a.trial '' E) := by
    rw [Set.image_image]
    apply Set.image_congr
    intro x hx
    rw [eq _ (a.trial_lt x),imageOf,node,l x hx]
  rw [same,←c.face_area i E h l]
  apply (u.local_area f b).bound cf _ (h.image c.trial_cont)
  rintro _ ⟨x,_,rfl⟩
  rw [mem_closedBall,dist_zero_right]
  exact (a.trial_size x).trans (by norm_num)

theorem bound (E : Set S) (h : IsCompact E) : u.area (u.imageOf a '' E) ≤ μ E := by
  let e := fun i : Symmetry.G => E ∩ {x | a.label x = i}
  have eq : ⋃ i, e i = E := by ext x; simp [e]
  have compact (i) : IsCompact (e i) :=
    h.inter_right (isClosed_eq c.label continuous_const)
  have disj : Pairwise (Function.onFun Disjoint e) := by
    intro i j ne
    exact Set.disjoint_left.mpr (fun _ hx hy => ne (hx.2.symm.trans hy.2))
  calc
    u.area (u.imageOf a '' E) = u.area (⋃ i, u.imageOf a '' e i) := by rw [← Set.image_iUnion,eq]
    _ ≤ ∑' i, u.area (u.imageOf a '' e i) := measure_iUnion_le _
    _ ≤ ∑' i, μ (e i) := ENNReal.tsum_le_tsum
      (fun i => u.one_face c i _ (compact i) (fun _ hx => hx.2))
    _ = μ E := by rw [← measure_iUnion disj (fun i => (compact i).isClosed.measurableSet),eq]

#print axioms onto
#print axioms bound
end MetricCover
end
end Klein.Stability.Tiles.Triangulation
