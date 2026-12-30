import UPlace

/-! The cut has its original topology and measure. Its center map
takes values in the arithmetic disk and meets every orbit. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz DeckFrame _root_.Metric
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g}

section
variable (a)

def node (x : S) := place (a.label x) (a.trial x)

omit [TopologicalSpace S] in
theorem trial_size (x : S) : ‖a.trial x‖ ≤ 0.301 := by
  rw [trial,diskNorm]
  convert (a.chamber.pointAt x).radius using 1
  norm_num

omit [TopologicalSpace S] in
theorem trial_lt (x : S) : ‖a.trial x‖ < 1 := (a.trial_size x).trans_lt (by norm_num)

omit [TopologicalSpace S] in
theorem node_in (x : S) : ‖a.node x‖ < 1 := place_in _ (a.trial_lt x)

end
namespace Cut
variable (c : Cut a sector)
include c

theorem node_cont : Continuous a.node := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h : ∀ᶠ y in 𝓝 x, a.label y = a.label x :=
    c.label.continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({a.label x} : Set Symmetry.G)).mem_nhds (Set.mem_singleton _))
  have w := (place_cont (a.label x)).comp_continuous c.trial_cont
    (fun y => by simpa [mem_ball] using a.trial_lt y)
  apply (w.continuousAt (x:=x)).congr_of_eventuallyEq
  filter_upwards [h] with y e
  simp [node,e]

theorem full {z : ℂ} (hz : ‖z‖ < 1) : ∃ x, Related gamma (a.node x) z := by
  obtain ⟨t,ht,i,h⟩ := place_cover hz
  obtain ⟨x,hx,e⟩ := c.exists_at i ht
  exact ⟨x,by rwa [node,hx,e]⟩

theorem second [CompactSpace S] : SecondCountableTopology S := by
  have e : Topology.IsClosedEmbedding (fun x => (a.label x,a.trial x)) :=
    (c.label.prodMk c.trial_cont).isClosedEmbedding fun _ _ h =>
      c.inject (congrArg (fun p : Symmetry.G × ℂ => p.1) h) (congrArg (fun p : Symmetry.G × ℂ => p.2) h)
  exact e.isInducing.secondCountableTopology

theorem face_area [BorelSpace S] [CompactSpace S] [T2Space S] (i : Symmetry.G)
    (E : Set S) (h : IsCompact E) (l : ∀ x ∈ E, a.label x = i) :
    hyperbolicPatch (a.trial '' E) = μ E := by
  let k := relative i 0
  let m := a.move slides k
  have d : IsCompact (m '' E) := h.image (c.move_cont k)
  have l0 : ∀ x ∈ m '' E, a.label x = 0 := by
    rintro _ ⟨y,hy,rfl⟩
    have eq : m y = a.basePoint y := by
      apply (a.move slides i).injective
      rw [show i = a.label y from (l y hy).symm]
      unfold m k
      rw [←l y hy,←a.move_times _ _ _ (times_relative (a.label y) 0),a.move_one,a.rebuild]
    rw [eq,a.label_base]
  have u : a.trial '' E = a.trial '' (m '' E) := by
    rw [Set.image_image]
    exact Set.image_congr fun y _ => (c.trial_move k y).symm
  rw [u,c.area_eq _ d l0,←(a.iso slides k).measure_preimage d.measurableSet.nullMeasurableSet]
  exact congrArg μ (Set.preimage_image_eq _ (a.move slides k).injective)

#print axioms full
#print axioms face_area
end Cut
end
end Klein.Stability.Tiles.Triangulation
