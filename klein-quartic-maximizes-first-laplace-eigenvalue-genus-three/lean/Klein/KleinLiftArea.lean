import VUniformization

/-! # Hyperbolic area on an injective disk patch

The local area identity extends to each compact subset on which the
disk projection is injective. Compact induction on closures keeps
both pieces and their intersection compact. Injectivity identifies
the image of the intersection in the inclusion-exclusion formula. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Symmetry.Canonical ComplexColumn _root_.Metric
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 34000

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

theorem lift_area (u : UpperUniformization) (E : Set ℂ) (c : IsCompact E)
    (h : E ⊆ ball (0:ℂ) 1) (i : Set.InjOn u.data.disk.point E) :
    u.area (u.data.disk.point '' E) = hypArea E := by
  letI : IsFiniteMeasure u.area := u.data.finite
  let f := u.data.disk.point
  let A : Measure ℂ := volume.withDensity fun z => ENNReal.ofReal (4/(1-‖z‖^2)^2)
  have area (T : Set ℂ) (cT : IsCompact T) : A T = hypArea T :=
    withDensity_apply _ cT.measurableSet
  have cf : ContinuousOn f E := by
    apply (u.data.disk.uniformizer.map_cont.mono h).congr
    intro z hz
    exact (u.data.disk.reads _ (by simpa [mem_ball] using h hz)).symm
  let P := fun V : Set ℂ => ∀ K : Set ℂ, IsCompact K → K ⊆ closure V → K ⊆ E →
    u.area (f '' K) = A K
  have all : P E := by
    refine c.induction_on (p:=P) ?_ ?_ ?_ ?_
    · intro K _ k _
      rw [closure_empty,Set.subset_empty_iff] at k
      simp [k]
    · intro U V sub v K k b
      exact v K k (b.trans (closure_mono sub))
    · intro U V a b K k sub d
      rw [closure_union] at sub
      let L := K ∩ closure U
      let R := K ∩ closure V
      have l : IsCompact L := k.inter_right isClosed_closure
      have r : IsCompact R := k.inter_right isClosed_closure
      have ld : L ⊆ E := Set.inter_subset_left.trans d
      have rd : R ⊆ E := Set.inter_subset_left.trans d
      have eq : L ∪ R = K := by
        rw [show L ∪ R = K ∩ (closure U ∪ closure V) from
          (Set.inter_union_distrib_left _ _ _).symm,Set.inter_eq_self_of_subset_left sub]
      have m := (r.image_of_continuousOn (cf.mono rd)).measurableSet
      apply (ENNReal.add_left_inj (measure_ne_top u.area (f '' L ∩ f '' R))).mp
      rw [←eq,Set.image_union,measure_union_add_inter _ m,←i.image_inter ld rd,
        a _ l Set.inter_subset_right ld,b _ r Set.inter_subset_right rd,
        a _ (l.inter_right r.isClosed) (fun _ hz => hz.1.2) (fun _ hz => ld hz.1),
        measure_union_add_inter _ r.measurableSet]
    · intro z hz
      obtain ⟨U,o,m,_,e⟩ := u.data.metric z (by simpa [mem_ball] using h hz)
      obtain ⟨V,v,t,q⟩ := exists_mem_nhds_isClosed_subset (o.mem_nhds m)
      refine ⟨V,mem_nhdsWithin_of_mem_nhds v,?_⟩
      intro K k sub _
      rw [t.closure_eq] at sub
      exact (e K k (sub.trans q)).trans (area K k).symm
  exact (all E c subset_closure (Set.Subset.refl _)).trans (area E c)

#print axioms lift_area
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
