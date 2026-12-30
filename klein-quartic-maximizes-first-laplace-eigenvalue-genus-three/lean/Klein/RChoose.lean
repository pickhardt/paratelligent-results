import RLayout
import RQuotCone

/-! Choose the first closed face containing a point of the quotient. The
inverse is single-valued on each face. Every closed set pulls back to
a finite union of differences of closed sets. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Finset Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

variable {S : Type} [MeasurableSpace S] {μ : Measure S}

section
variable {B H : Type} [TopologicalSpace S] [CompactSpace S] [BorelSpace S]
  [MeasurableSpace B] [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν : Measure B}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : ℝ}

theorem choose_lift (a : Triangulation H μ ν g) (f : S → KleinCurve)
    (hc : Continuous f) (hs : Function.Surjective f) (cl : Continuous a.label)
    (inj : ∀ x y, a.label x = a.label y → f x = f y → x=y) :
    ∃ s : KleinCurve → S, Measurable s ∧ ∀ y, f (s y) = y := by
  classical
  have minimal (y : KleinCurve) : ∃ x, f x = y ∧ ∀ z, f z = y → a.label x ≤ a.label z := by
    let I := Finset.univ.filter (fun i => ∃ z, f z = y ∧ a.label z = i)
    have inside (z : S) (e : f z = y) : a.label z ∈ I :=
      mem_filter.mpr ⟨mem_univ _,z,e,rfl⟩
    obtain ⟨z,hz⟩ := hs y
    have r : I.Nonempty := ⟨_,inside z hz⟩
    obtain ⟨x,ex,hx⟩ := (mem_filter.mp (I.min'_mem r)).2
    refine ⟨x,ex,?_⟩
    intro t et
    rw [hx]
    exact I.min'_le _ (inside t et)
  choose s sec small using minimal
  refine ⟨s,measurable_of_isClosed ?_,sec⟩
  intro A hA
  have split : s ⁻¹' A =
      ⋃ i : Symmetry.G, f '' (A ∩ {x | a.label x = i}) \ f '' {x | a.label x < i} := by
    ext y
    constructor
    · intro hy
      refine Set.mem_iUnion.mpr ⟨a.label (s y),⟨s y,⟨hy,rfl⟩,sec y⟩,?_⟩
      rintro ⟨z,hz,e⟩
      exact (not_lt_of_ge (small y z e)) hz
    · intro hy
      obtain ⟨i,⟨z,⟨hz,hiz⟩,e⟩,none⟩ := Set.mem_iUnion.mp hy
      have g : a.label z = i := hiz
      have lo := small y z e
      have hi : a.label z ≤ a.label (s y) := le_of_not_gt fun t =>
        none ⟨s y,show a.label (s y) < i by rwa [←g],sec y⟩
      have eq := inj (s y) z (le_antisymm lo hi) ((sec y).trans e.symm)
      exact Set.mem_preimage.mpr (eq.symm ▸ hz)
  rw [split]
  apply MeasurableSet.iUnion
  intro i
  have closed : IsClosed {x | a.label x < i} :=
    (isClosed_discrete {j : Symmetry.G | j < i}).preimage cl
  exact (hc.isClosedMap _ (hA.inter (isClosed_eq cl continuous_const))).measurableSet.diff
    (hc.isClosedMap _ closed).measurableSet

end

theorem selector_preserves {ρ : Measure KleinCurve} {f : S → KleinCurve}
    (mp : MeasurePreserving f μ ρ) (single : ∀ᵐ x ∂μ, ∀ y, f y = f x → y = x)
    {s : KleinCurve → S} (ms : Measurable s) (sec : ∀ y, f (s y) = y) :
    MeasurePreserving s ρ μ := by
  have e : s ∘ f =ᵐ[μ] id := single.mono fun x h => h (s (f x)) (sec (f x))
  refine ⟨ms,?_⟩
  rw [← mp.map_eq,Measure.map_map ms mp.measurable,Measure.map_congr e,Measure.map_id]

#print axioms choose_lift
#print axioms selector_preserves
end
end Klein.Stability.Tiles.Triangulation
