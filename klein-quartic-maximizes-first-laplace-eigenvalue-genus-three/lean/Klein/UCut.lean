import UTriangleCompact
import RBaseArea

/-! The coordinate used for spectral tests also realizes the template.
The chamber product measure gives the area of every compact subset
of a single face. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H μ ν g}
attribute [local instance] Atlas.Chamber.measurable Atlas.Chamber.finite

def trial (a : Triangulation H μ ν g) (x : S) := diskCoord (a.chamber.pointAt x)

structure Cut (a : Triangulation H μ ν g) (D : Set ℂ) : Prop where
  label : Continuous a.label
  coords : Continuous (fun x => diskCoord (a.chamber.pointAt x))
  range_eq : Set.range (fun t => diskCoord (a.chamber.point t)) = D
  unique : Function.Injective (fun t => diskCoord (a.chamber.point t))
  measure : MeasurePreserving (fun t => diskCoord (a.chamber.point t))
    a.chamber.area (hyperbolicPatch.restrict D)

namespace Cut
variable {D : Set ℂ} (c : Cut a D)
include c

theorem trial_in (x : S) : a.trial x ∈ D := by
  rw [←c.range_eq]
  exact ⟨(a.chamber.cut x).2,rfl⟩

theorem trial_cont : Continuous a.trial := c.coords

def position (x : S) : D := ⟨a.trial x,c.trial_in x⟩

theorem position_move (k : Symmetry.G) (x : S) :
    c.position (a.move slides k x) = c.position x := by
  apply Subtype.ext
  change a.trial (a.move slides k x) = a.trial x
  rw [trial,Atlas.Chamber.pointAt,move,a.chamber.action_at]
  rfl

theorem trial_move (k : Symmetry.G) (x : S) :
    a.trial (a.move slides k x) = a.trial x := congrArg Subtype.val (c.position_move k x)

theorem trial_base (x : S) : a.trial (a.basePoint x) = a.trial x := by
  have h := c.trial_move (a.label x) (a.basePoint x)
  rw [a.rebuild] at h
  exact h.symm

theorem label_cont : Continuous a.label := c.label

theorem exists_at (k : Symmetry.G) {z : ℂ} (hz : z ∈ D) :
    ∃ x, a.label x = k ∧ a.trial x = z := by
  rw [←c.range_eq] at hz
  obtain ⟨t,rfl⟩ := hz
  refine ⟨a.chamber.cut.symm (k,t),?_⟩
  rw [Triangulation.label,trial,Atlas.Chamber.pointAt,MeasurableEquiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

theorem inject {x y : S} (h : a.label x = a.label y) (e : a.trial x = a.trial y) :
    x = y := a.chamber.cut.injective (Prod.ext h (c.unique e))

theorem move_cont [CompactSpace S] (k : Symmetry.G) : Continuous (a.move slides k) := by
  have e : Topology.IsClosedEmbedding (fun x => (a.label x,a.trial x)) :=
    (c.label.prodMk c.trial_cont).isClosedEmbedding fun _ _ h =>
      c.inject (congrArg (fun p : Symmetry.G × ℂ => p.1) h) (congrArg (fun p : Symmetry.G × ℂ => p.2) h)
  have hk : Continuous (relative k).symm := continuous_of_discreteTopology
  apply e.isInducing.continuous_iff.mpr
  simp only [Function.comp_def,a.label_move,c.trial_move]
  exact (hk.comp c.label).prodMk c.trial_cont

theorem area_eq (E : Set S) (cpt : IsCompact E) (h : ∀ x ∈ E, a.label x = 0) :
    hyperbolicPatch (a.trial '' E) = μ E := by
  let u := fun t => diskCoord (a.chamber.point t)
  let P := a.trial '' E
  let V := u ⁻¹' P
  have mp : MeasurableSet P := (cpt.image c.trial_cont).measurableSet
  have mv : MeasurableSet V := c.measure.measurable mp
  have sub : P ⊆ D := by
    rintro _ ⟨x,_,rfl⟩
    exact c.trial_in x
  have evt : a.chamber.cut ⁻¹' (({0} : Set Atlas.Face) ×ˢ V) = E := by
    ext x
    constructor
    · rintro ⟨(hx : a.label x = 0),y,hy,(e : a.trial y = a.trial x)⟩
      exact (c.inject ((h y hy).trans hx.symm) e) ▸ hy
    · intro hx
      exact ⟨h x hx,x,hx,rfl⟩
  change hyperbolicPatch P = μ E
  have ev := c.measure.measure_preimage mp.nullMeasurableSet
  rw [Measure.restrict_apply mp,Set.inter_eq_self_of_subset_left sub] at ev
  rw [←ev]
  change a.chamber.area V = μ E
  have eq := a.chamber.split.measure_preimage
    (((measurableSet_singleton (0:Atlas.Face)).prod mv).nullMeasurableSet)
  rw [evt,Measure.prod_prod,Measure.count_singleton,one_mul] at eq
  exact eq.symm

theorem mass (E : Set S) (cpt : IsCompact E) (h : ∀ x ∈ E, a.label x = 0) :
    hyperbolicPatch (a.trial '' E) ≤ μ E := (c.area_eq E cpt h).le

#print axioms move_cont
#print axioms exists_at
#print axioms inject
#print axioms mass
end Cut
end
end Klein.Stability.Tiles.Triangulation

