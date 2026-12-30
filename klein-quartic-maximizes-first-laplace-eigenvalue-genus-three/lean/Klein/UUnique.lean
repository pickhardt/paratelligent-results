import UMetric

/-! Distinct orbits can be separated in the disk. If they had a common
image, two disjoint open subsets of the cut surface would have images
overlapping on a nonempty open subset of the quartic. Equality of the
total areas excludes this. -/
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


attribute [local instance] MetricCover.finite
namespace MetricCover

def patch (a : Triangulation H μ ν g) (V : Set ℂ) : Set S :=
  a.node ⁻¹' {w : ℂ | ‖w‖ < 1 ∧ ∃ v ∈ V, Related gamma w v}

variable (u : MetricCover) (c : Cut a sector)
include c

theorem covers (V : Set ℂ) :
    u.disk.mapDisk '' (V ∩ ball 0 1) ⊆ u.imageOf a '' patch a V := by
  rintro _ ⟨x,⟨m,hx⟩,rfl⟩
  have hx' : ‖x‖ < 1 := by simpa [mem_ball] using hx
  obtain ⟨y,hy⟩ := c.full hx'
  exact ⟨y,⟨a.node_in y,x,m,hy⟩,u.invariant _ _ (a.node_in y) hx' hy⟩

variable [CompactSpace S] [T2Space S] [BorelSpace S]

theorem unique {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (e : u.disk.mapDisk x = u.disk.mapDisk y) : Related gamma x y := by
  by_contra ne
  obtain ⟨U,V,o,p,h,k,dis⟩ := nearby hx hy ne
  have d : Disjoint (patch a U) (patch a V) := by
    apply Set.disjoint_left.mpr
    rintro t ⟨ht,w,m,r⟩ ⟨_,v,n,s⟩
    have hw : ‖w‖ < 1 := by
      obtain ⟨f,_,rfl⟩ := r
      exact f.maps ht
    exact dis w m v n (orbit_trans hw (orbit_symm ht r) s)
  have mass : u.area Set.univ = μ Set.univ :=
    (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (u.mass.trans a.chamber.area_total.symm)
  letI := c.second
  have z := no_overlap μ u.area (u.imageOf a) (u.image_cont c) (u.onto c) mass (u.bound c)
    _ _ ((saturation_open _ o).preimage c.node_cont)
    ((saturation_open _ p).preimage c.node_cont) d
  have op := (u.disk.open_image (U ∩ ball 0 1) (o.inter isOpen_ball) Set.inter_subset_right).inter
    (u.disk.open_image (V ∩ ball 0 1) (p.inter isOpen_ball) Set.inter_subset_right)
  refine u.disk.positive u.area u.local_area hx _ op ?_ ?_
  · exact ⟨⟨x,⟨h,by simpa [mem_ball] using hx⟩,rfl⟩,
           ⟨y,⟨k,by simpa [mem_ball] using hy⟩,e.symm⟩⟩
  · exact measure_mono_null (Set.inter_subset_inter (u.covers c _) (u.covers c _)) z

def projection (u : MetricCover) (c : Cut a sector) : Projection where
  disk := u.disk
  fibers := fun x y hx hy => (u.disk.eq_iff hx hy).symm.trans
    ⟨u.unique c hx hy,u.invariant x y hx hy⟩

#print axioms unique
#print axioms projection
end MetricCover
end
end Klein.Stability.Tiles.Triangulation
