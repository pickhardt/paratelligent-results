import UFold
import UUnique

/-! Exact equivalence at every point of the cut surface, vertices
included. Two different incident sets would force two disjoint open
subsets of the cut surface to cover a common neighborhood. -/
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


def strip (a : Triangulation H μ ν g) (x : S) (V : Set ℂ) : Set S :=
  (a.label ⁻¹' {j | Star (a.trial x) (a.label x) j}) ∩ (a.trial ⁻¹' V)

attribute [local instance] MetricCover.finite
namespace MetricCover
variable (u : MetricCover) (c : Cut a sector)
include c

theorem strip_open (x : S) {V : Set ℂ} (o : IsOpen V) : IsOpen (strip a x V) :=
  ((isOpen_discrete _).preimage c.label).inter (o.preimage c.trial_cont)

theorem strip_nhds (x : S) {V : Set ℂ} (h : V ∈ 𝓝 (a.trial x)) :
    u.imageOf a '' strip a x V ∈ 𝓝 (u.imageOf a x) := by
  have reach : ∀ᶠ y in 𝓝 (a.node x), ‖y‖ < 1 ∧ u.disk.mapDisk y ∈ u.imageOf a '' strip a x V := by
    have sm : ball (0:ℂ) 1 ∈ 𝓝 (a.node x) := isOpen_ball.mem_nhds (by simpa [mem_ball] using a.node_in x)
    filter_upwards [sm,fold_near (c.trial_in x) (a.label x) V h] with y hy e
    obtain ⟨j,l,t,⟨m,v⟩,k⟩ := e
    obtain ⟨w,b,d⟩ := c.exists_at j m
    have n : ‖y‖ < 1 := by simpa [mem_ball] using hy
    refine ⟨n,w,⟨?_,?_⟩,u.invariant _ _ (a.node_in w) n ?_⟩
    · change Star _ _ (a.label w)
      rwa [b]
    · change a.trial w ∈ V
      rwa [d]
    · rwa [node,b,d]
  obtain ⟨W,s,o,m⟩ := _root_.mem_nhds_iff.mp reach
  have sub : W ⊆ ball (0:ℂ) 1 := fun y hy => by simpa [mem_ball] using (s hy).1
  refine Filter.mem_of_superset ((u.disk.open_image W o sub).mem_nhds ⟨_,m,rfl⟩) ?_
  rintro _ ⟨y,hy,rfl⟩
  exact (s hy).2

variable [CompactSpace S] [T2Space S] [BorelSpace S]

theorem common {x y : S} (e : u.imageOf a x = u.imageOf a y) (U V : Set ℂ)
    (o : IsOpen U) (p : IsOpen V) (h : a.trial x ∈ U) (k : a.trial y ∈ V) :
    ((strip a x U) ∩ (strip a y V)).Nonempty := by
  by_contra empty
  have d : Disjoint (strip a x U) (strip a y V) :=
    Set.disjoint_left.mpr (fun t m n => empty ⟨t,m,n⟩)
  have mass : u.area Set.univ = μ Set.univ :=
    (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (u.mass.trans a.chamber.area_total.symm)
  letI := c.second
  have q := no_overlap μ u.area (u.imageOf a) (u.image_cont c) (u.onto c) mass (u.bound c)
    _ _ (strip_open c x o) (strip_open c y p) d
  have v := u.strip_nhds c y (p.mem_nhds k)
  rw [←e] at v
  obtain ⟨W,s,r,m⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem (u.strip_nhds c x (o.mem_nhds h)) v)
  exact u.disk.positive u.area u.local_area (a.node_in x) W r m (measure_mono_null s q)

theorem glued_iff (x y : S) : u.imageOf a x = u.imageOf a y ↔
    a.trial x = a.trial y ∧ Star (a.trial x) (a.label x) (a.label y) := by
  constructor
  · intro e
    have eq : a.trial x = a.trial y := by
      by_contra ne
      obtain ⟨U,V,o,p,h,k,d⟩ := t2_separation ne
      obtain ⟨w,l,r⟩ := u.common c e U V o p h k
      exact Set.disjoint_left.mp d l.2 r.2
    obtain ⟨w,l,r⟩ := u.common c e _ _ isOpen_univ isOpen_univ (Set.mem_univ _) (Set.mem_univ _)
    have m : Star (a.trial x) (a.label y) (a.label w) := by rw [eq]; exact r.1
    exact ⟨eq,Relation.EqvGen.trans _ _ _ l.1 (Relation.EqvGen.symm _ _ m)⟩
  · rintro ⟨e,s⟩
    apply u.invariant _ _ (a.node_in x) (a.node_in y)
    rw [node,node,←e]
    exact star_sound (a.trial_lt x) s

#print axioms glued_iff
end MetricCover
end
end Klein.Stability.Tiles.Triangulation
