import YProjectMeasure

/-! # The zero-extended shear lies in every Lᵖ space
Pulling the rectangle back through the area identity bounds the
cutoff derivative almost everywhere on each strip. The frame phase
drops out of the norm. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000
set_option synthInstance.maxHeartbeats 160000
open Hurwitz DeckFrame Broken
open scoped RealInnerProductSpace ENNReal

namespace ProjectionLaw

variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {m : Measure S} [IsFiniteMeasure m]
  {ν' : Measure B} [IsFiniteMeasure ν'] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H m ν' g}
  {D : Gallery.Readout} {M : Glass.Mirrors g D}
  {p : HolomorphicPeriods M.count} {q : Shear a M} {d : Seed a}


theorem axial_size (b : Axial) (t : ℝ) : ‖b.field t‖ = |t| / 2 := by
  have n : ‖(b.c:ℂ) + Complex.I * b.s‖^2 = 1 := by
    simp [Complex.sq_norm,Complex.normSq_apply]
    simpa only [pow_two] using b.unit
  have s : |b.sign| = 1 := by
    have j := b.orientation
    rcases sq_eq_one_iff.mp j with h|h <;> simp [h]
  rw [Axial.field,norm_mul,norm_pow,n,one_mul,norm_div,norm_mul,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,s,Complex.norm_I,one_mul,one_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num

variable (q)

omit [IsFiniteMeasure m] [TopologicalSpace S] in
private theorem inside_rect {w : Gallery.Collar g} (u : Strip m w) :
    ∀ᵐ x ∂m, x ∈ u.region → (u.coord x).2 ∈ Set.Icc 0 w.R := by
  apply (ae_restrict_iff' u.measurable).mp
  have h : ∀ᵐ p ∂Measure.map u.coord (m.restrict u.region), p.2 ∈ Set.Icc 0 w.R := by
    rw [u.area]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    rw [rectangle,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    exact Set.Ioc_subset_Icc_self hp.2
  exact (ae_map_iff u.regular (measurableSet_Icc.preimage measurable_snd)).mp h

omit [TopologicalSpace S] in
theorem shear_bound : ∃ C : ℝ, ∀ᵐ x ∂m, ‖q.m x‖ ≤ C := by
  have h (k : Fin M.count) := (isCompact_Icc (a:=0) (b:=(M.collar k).R)).exists_bound_of_continuousOn
    (M.collar k).smooth.continuousOn
  choose C hc using h
  refine ⟨∑ k, |C k| / 2,?_⟩
  filter_upwards [ae_all_iff.mpr (fun k => inside_rect (q.strip k))] with x hx
  unfold Shear.m
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  by_cases e : x ∈ (q.strip k).region
  · rw [Set.indicator_of_mem e,axial_size]
    exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans
      ((hc k _ (hx k e)).trans (le_abs_self _))) (by norm_num)
  · rw [Set.indicator_of_not_mem e,norm_zero]
    positivity

variable [CompactSpace S] [BorelSpace S]

theorem shear_memLp (P : Plane a) (r : Restriction P.generator.seed q p) (k : ℝ≥0∞) :
    MemLp q.m k m := by
  obtain ⟨C,hC⟩ := shear_bound q
  exact MemLp.of_bound (measurable_vectors P.quartic q.m
    (fun {_} hw => weak_harmonic r P.basis hw)) C hC

theorem residual_memLp (P : Plane a) (r : Restriction P.generator.seed q p) (k : ℝ≥0∞) :
    MemLp (residual P.generator.seed q p) k m := by
  have c := P.generator.seed.continuous_field p.periods.tangent
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  exact (shear_memLp q P r k).sub
    (MemLp.of_bound c.aestronglyMeasurable C (Filter.Eventually.of_forall
      (fun x => hC x (Set.mem_univ _))))

#print axioms shear_memLp
#print axioms residual_memLp
end ProjectionLaw
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
