import VUniformization

/-! # A measurable section of the chamber quotient

Choose the least chamber label over each point. The quotient is
injective on a single closed face. The full preimage of a face image
has exactly the same area as that face, so the choice of a label
affects only a null set. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Symmetry.Canonical

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

variable (u : UpperUniformization)

private theorem placement_cont : Continuous u.placeMap := by
  change Continuous u.data.placePoint
  rw [← u.data.placed]
  exact point_cont _

private theorem placement_onto : Function.Surjective u.placeMap := by
  change Function.Surjective u.data.placePoint
  rw [← u.data.placed]
  exact onto _

private theorem same_label {x y : Faces} (a : x.1 = y.1)
    (e : u.placeMap x = u.placeMap y) : x = y := by
  have b : surfacePoint u.data.edge x = surfacePoint u.data.edge y := by
    rw [u.data.placed]
    exact e
  exact Prod.ext a (Subtype.ext ((Standard.glued_iff _ _ _).mp b).1)

private theorem first_face (z : KleinCurve) :
    ∃ x, u.placeMap x = z ∧ ∀ y, u.placeMap y = z → x.1 ≤ y.1 := by
  classical
  let I := Finset.univ.filter (fun i : Face => ∃ y, u.placeMap y = z ∧ y.1 = i)
  have mem (y : Faces) (e : u.placeMap y = z) : y.1 ∈ I :=
    mem_filter.mpr ⟨mem_univ _,y,e,rfl⟩
  obtain ⟨b,hb⟩ := placement_onto u z
  have r : I.Nonempty := ⟨_,mem b hb⟩
  obtain ⟨x,e,h⟩ := (mem_filter.mp (I.min'_mem r)).2
  exact ⟨x,e,fun y hy => h ▸ I.min'_le _ (mem y hy)⟩

def choose (z : KleinCurve) : Faces := (first_face u z).choose

theorem right (z : KleinCurve) : u.placeMap (choose u z) = z :=
  (first_face u z).choose_spec.1

theorem choose_measurable : Measurable (choose u) := by
  apply measurable_of_isClosed
  intro A hA
  have small (z : KleinCurve) (y : Faces) (e : u.placeMap y = z) :
      (choose u z).1 ≤ y.1 := (first_face u z).choose_spec.2 _ e
  have split : choose u ⁻¹' A =
      ⋃ i : Face, u.placeMap '' (A ∩ {x : Faces | x.1 = i}) \
        u.placeMap '' {x : Faces | x.1 < i} := by
    ext z
    constructor
    · intro h
      refine Set.mem_iUnion.mpr ⟨(choose u z).1,⟨choose u z,⟨h,rfl⟩,right u z⟩,?_⟩
      rintro ⟨y,a,e⟩
      exact (not_lt_of_ge (small z y e)) a
    · intro h
      obtain ⟨i,⟨x,⟨hx,hix⟩,e⟩,none⟩ := Set.mem_iUnion.mp h
      have g : x.1 = i := hix
      have hi : x.1 ≤ (choose u z).1 := le_of_not_gt fun t =>
        none ⟨choose u z,show (choose u z).1 < i by rwa [←g],right u z⟩
      have eq := same_label u (le_antisymm (small z x e) hi) ((right u z).trans e.symm)
      exact Set.mem_preimage.mpr (eq.symm ▸ hx)
  rw [split]
  apply MeasurableSet.iUnion
  intro i
  have closed : IsClosed {x : Faces | x.1 < i} :=
    (isClosed_discrete {j : Face | j < i}).preimage continuous_fst
  have c := (placement_cont u).isClosedMap
  exact (c _ (hA.inter (isClosed_eq continuous_fst continuous_const))).measurableSet.diff
    (c _ closed).measurableSet

private theorem saturated (i : Face) :
    ∀ᵐ x ∂μ, x ∈ u.placeMap ⁻¹' (u.placeMap '' {y : Faces | y.1 = i}) → x.1 = i := by
  let E := {y : Faces | y.1 = i}
  have c : IsCompact E := (isClosed_eq continuous_fst continuous_const).isCompact
  have a := u.compact_image _ c
  rw [← u.measure.map_eq,Measure.map_apply u.measure.measurable
    (c.image (placement_cont u)).measurableSet] at a
  have n : μ ((u.placeMap ⁻¹' (u.placeMap '' E)) \ E) = 0 := by
    rw [measure_diff (Set.subset_preimage_image _ _) c.measurableSet.nullMeasurableSet
      (measure_ne_top _ _),
      a,tsub_self]
  rw [ae_iff]
  refine measure_mono_null ?_ n
  intro x hx
  exact _root_.not_imp.mp hx

theorem ae_left : ∀ᵐ x ∂μ, choose u (u.placeMap x) = x := by
  filter_upwards [ae_all_iff.mpr (saturated u)] with x hx
  have e := right u (u.placeMap x)
  exact same_label u (hx (choose u (u.placeMap x)).1 ⟨_,rfl,e⟩).symm e

theorem choose_preserving : MeasurePreserving (choose u) u.area μ := by
  have e : choose u ∘ u.placeMap =ᵐ[μ] _root_.id := ae_left u
  refine ⟨choose_measurable u,?_⟩
  rw [← u.measure.map_eq,Measure.map_map (choose_measurable u) u.measure.measurable,
    Measure.map_congr e,Measure.map_id]

#print axioms choose_measurable
#print axioms right
#print axioms ae_left
#print axioms choose_preserving

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

