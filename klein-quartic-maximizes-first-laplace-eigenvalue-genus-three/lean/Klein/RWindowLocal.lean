import RWindowArea

/-! Local area comparison extends to the closed patch. Compact induction
uses the closure of each piece so that the two parts of a compact test
set and their overlap remain compact. Injectivity identifies the overlap
of their images, allowing the inclusion-exclusion identities to cancel. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical ComplexColumn _root_.Metric
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g}

namespace Layout
variable (r : Layout a)

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

theorem window_exact (x : S) (ρ : Measure KleinCurve) [IsFiniteMeasure ρ]
    (inj : Set.InjOn (r.window x) (closedBall (0:ℂ) 0.753))
    (loc : ∀ z ∈ closedBall (0:ℂ) 0.753, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ E : Set ℂ, IsCompact E → E ⊆ U → E ⊆ closedBall (0:ℂ) 0.753 →
        ρ (r.window x '' E) = hyperbolicPatch E) :
    ∀ E : Set ℂ, IsCompact E → E ⊆ closedBall (0:ℂ) 0.753 →
      ρ (r.window x '' E) = hyperbolicPatch E := by
  let K := closedBall (0:ℂ) 0.753
  let f := r.window x
  let same := fun E : Set ℂ => ρ (f '' E) = hyperbolicPatch E
  have glue (A B : Set ℂ) (cB : IsCompact B) (hA : A ⊆ K) (hB : B ⊆ K)
      (aA : same A) (aB : same B) (aI : same (A ∩ B)) : same (A ∪ B) := by
    have cf : ContinuousOn f B := (r.window_continuous x).mono
      (hB.trans (closedBall_subset_ball (by norm_num)))
    have m := (cB.image_of_continuousOn cf).measurableSet
    unfold same at *
    apply (ENNReal.add_left_inj (measure_ne_top ρ (f '' A ∩ f '' B))).mp
    rw [Set.image_union,measure_union_add_inter _ m,←inj.image_inter hA hB,
      aA,aB,aI,measure_union_add_inter _ cB.measurableSet]
  let P := fun T : Set ℂ => ∀ E : Set ℂ, IsCompact E → E ⊆ closure T → E ⊆ K → same E
  have all : P K := by
    refine (isCompact_closedBall _ _).induction_on (p:=P) ?_ ?_ ?_ ?_
    · intro E _ he _
      rw [closure_empty,Set.subset_empty_iff] at he
      simp [same,he]
    · intro A B h hB E cE he
      exact hB _ cE (he.trans (closure_mono h))
    · intro A B hA hB E cE he hK
      rw [closure_union] at he
      let L := E ∩ closure A
      let R := E ∩ closure B
      have cL : IsCompact L := cE.inter_right isClosed_closure
      have cR : IsCompact R := cE.inter_right isClosed_closure
      have hL : L ⊆ K := Set.inter_subset_left.trans hK
      have hR : R ⊆ K := Set.inter_subset_left.trans hK
      have e : L ∪ R = E := by
        rw [show L ∪ R = E ∩ (closure A ∪ closure B) from
          (Set.inter_union_distrib_left _ _ _).symm,Set.inter_eq_self_of_subset_left he]
      rw [←e]
      refine glue L R cR hL hR (hA _ cL Set.inter_subset_right hL)
        (hB _ cR Set.inter_subset_right hR) ?_
      exact hA _ (cL.inter_right cR.isClosed) (fun _ hz => hz.1.2)
        (fun _ hz => hL hz.1)
    · intro z hz
      obtain ⟨U,o,hu,h⟩ := loc z hz
      obtain ⟨T,ht,ct,tu⟩ := exists_mem_nhds_isClosed_subset (o.mem_nhds hu)
      refine ⟨T,mem_nhdsWithin_of_mem_nhds ht,?_⟩
      intro E cE he
      rw [ct.closure_eq] at he
      exact h E cE (he.trans tu)
  intro E cE hE
  exact all E cE (hE.trans subset_closure) hE

#print axioms window_exact
end Layout
end
end Klein.Stability.Tiles.Triangulation
