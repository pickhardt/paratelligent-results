import RArea

/-! On a compact cut surface, a continuous surjection which does
not increase the area of any compact set and preserves total mass
takes disjoint open subsets to sets meeting in measure zero. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 25000

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S]

theorem no_overlap (μ : Measure S) [IsFiniteMeasure μ]
    (ρ : Measure KleinCurve) [IsFiniteMeasure ρ] (f : S → KleinCurve)
    (c : Continuous f) (s : Function.Surjective f) (mass : ρ Set.univ = μ Set.univ)
    (bound : ∀ E : Set S, IsCompact E → ρ (f '' E) ≤ μ E)
    (u v : Set S) (hu : IsOpen u) (hv : IsOpen v) (d : Disjoint u v) :
    ρ ((f '' u) ∩ (f '' v)) = 0 := by
  have upper (E : Set S) (hE : IsOpen E) :
      MeasurableSet (f '' E) ∧ ρ (f '' E) ≤ μ E := by
    letI : LocallyCompactSpace E := hE.locallyCompactSpace
    let K := fun n : ℕ => (Subtype.val : E → S) '' compactCovering E n
    have sub (n : ℕ) : K n ⊆ E := by rintro _ ⟨z,_,rfl⟩; exact z.property
    have eq : f '' E = ⋃ n, f '' K n := by
      rw [← Set.image_iUnion]
      apply congrArg (fun U => f '' U)
      ext z
      constructor
      · intro hz
        obtain ⟨n,hn⟩ := exists_mem_compactCovering (⟨z,hz⟩ : E)
        exact Set.mem_iUnion.mpr ⟨n,⟨z,hz⟩,hn,rfl⟩
      · intro h
        obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
        exact sub n hn
    have mono : Monotone (fun n => f '' K n) := fun i j h =>
      Set.image_mono (Set.image_mono (compactCovering_subset E h))
    have cK (n : ℕ) : IsCompact (K n) :=
      (isCompact_compactCovering E n).image continuous_subtype_val
    rw [eq,mono.measure_iUnion]
    exact ⟨MeasurableSet.iUnion fun n => ((cK n).image c).measurableSet,
      iSup_le fun n => (bound _ (cK n)).trans (measure_mono (sub n))⟩
  have lower (E : Set S) (hE : IsOpen E) : μ E ≤ ρ (f '' E) := by
    have eq : f '' E ∪ f '' Eᶜ = Set.univ := by
      rw [←Set.image_union,Set.union_compl_self,Set.image_univ,Set.range_eq_univ.mpr s]
    apply ENNReal.le_of_add_le_add_right (measure_ne_top μ Eᶜ)
    calc
      μ E + μ Eᶜ = ρ Set.univ := by rw [measure_add_measure_compl hE.measurableSet,mass]
      _ = ρ (f '' E ∪ f '' Eᶜ) := congrArg ρ eq.symm
      _ ≤ ρ (f '' E) + ρ (f '' Eᶜ) := measure_union_le _ _
      _ ≤ ρ (f '' E) + μ Eᶜ := add_le_add le_rfl (bound _ hE.isClosed_compl.isCompact)
  refine le_antisymm ?_ (zero_le _)
  apply ENNReal.le_of_add_le_add_left (measure_ne_top ρ (f '' u ∪ f '' v))
  rw [measure_union_add_inter _ (upper v hv).1,add_zero,← Set.image_union]
  exact (add_le_add (upper u hu).2 (upper v hv).2).trans
    (by rw [←measure_union d hv.measurableSet]; exact lower _ (hu.union hv))

#print axioms no_overlap
end
end Klein.Stability.Tiles.Triangulation

