import NCHolomorphic

/-! The permutation of the cut triangles is the left regular action of the
projective group.  Multiplication of the two orientation signs follows from
the point and line classes in the Fano action. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Projective ComplexColumn
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 30000

theorem labelled_element {u : Column.G} (h : u ∈ Column.group) :
    ∃ k : Symmetry.G, item k = u := by
  rw [← items] at h
  obtain ⟨k,_,hk⟩ := List.mem_map.mp h
  exact ⟨k,hk⟩

open Symmetry.Fano in
private theorem same_class (k : Symmetry.G) (x y : Vertex) :
    (act (item k) x).1 = (act (item k) y).1 ↔ x.1 = y.1 := by
  have e : relation (act (item k) x) (act (item k) y) = relation x y := by
    refine reflection_induction (fun g => relation (act g x) (act g y) = relation x y)
      ?_ ?_ _ (named k)
    · simp only [Symmetry.Fano.base]
    · intro i g hg h
      rw [left i g hg,left i g hg,generator,h]
  simpa only [relation,decide_eq_decide] using congrArg Prod.fst e

open Symmetry.Fano in
theorem times_sign (k l : Symmetry.G) : ((item k).times (item l)).sign =
    if (item k).sign then (item l).sign else !(item l).sign := by
  obtain ⟨j,h⟩ := labelled_element (times_mem _ _ (named k) (named l))
  have t := same_class k (act (item l) (Symmetry.Fano.point 0)) (Symmetry.Fano.point 0)
  rw [← compose _ _ (named k) (named l),← h,color,color,color] at t
  rw [← h]
  change ((!(item j).sign) = (!(item k).sign) ↔ (!(item l).sign) = false) at t
  cases u : (item k).sign <;> cases v : (item l).sign <;>
    cases w : (item j).sign <;> simp_all

private theorem product_label (k l : Symmetry.G) :
    (item k).times (item l) = item ((relative k).symm l) := by
  have e := times_relative k ((relative k).symm l)
  rwa [Equiv.apply_symm_apply] at e

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ} (a : Triangulation H μ ν g)

attribute [local instance] Atlas.Chamber.measurable

private theorem location (k : Symmetry.G) (x : S) :
    (a.chamber.cut (a.move slides k x)).1 = (relative k).symm (a.chamber.cut x).1 := by
  rw [move,a.chamber.action_at]
  rfl

theorem move_light (k : Symmetry.G) (x : S) :
    a.light (a.move slides k x) = (if (item k).sign then a.light x else !(a.light x)) := by
  rw [light,location,← product_label,times_sign]
  rfl

theorem move_times (k l j : Symmetry.G)
    (e : (item k).times (item l) = item j) (x : S) :
    a.move slides j x = a.move slides k (a.move slides l x) := by
  apply a.chamber.cut.injective
  apply Prod.ext
  · rw [location,location,location]
    apply item_inj
    rw [← product_label,← product_label,← product_label,← e,
      times_assoc _ _ _ (named k) (named l) (named _)]
  · simp only [move,a.chamber.action_at]

theorem move_one (x : S) : a.move slides 0 x = x := by
  apply a.chamber.cut.injective
  apply Prod.ext
  · rw [location]
    have e := (relative 0).apply_symm_apply (a.chamber.cut x).1
    rwa [start] at e
  · simp only [move,a.chamber.action_at]

theorem moves (x : S) : ∃ k : Symmetry.G, (item k).sign = true ∧ a.move slides k x ≠ x := by
  refine ⟨1,by rw [enumeration]; decide,?_⟩
  intro e
  have q := a.location 1 x
  rw [e] at q
  have r : relative 1 (a.chamber.cut x).1 = (a.chamber.cut x).1 := by
    nth_rw 1 [q]
    rw [Equiv.apply_symm_apply]
  have : (1:Symmetry.G) = 0 := (column (a.chamber.cut x).1).1
    (r.trans (start _).symm)
  exact absurd this (by decide)

#print axioms move_light
#print axioms move_times
#print axioms move_one
#print axioms moves
end
end Klein.Stability.Tiles.Triangulation
