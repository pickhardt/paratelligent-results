import KleinTensors

/-! # The period functional determines the orthogonal projection
No choice of a gauge vector field is used. Even before measurability of
the shear itself is known, its pairing with every harmonic field is
integrable by the scalar area formula on the strips. -/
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

def principal (d : Seed a) {n : ℕ} (p : HolomorphicPeriods n) : S → ℂ :=
  d.field p.periods.tangent

def residual (d : Seed a) (q : Shear a M) (p : HolomorphicPeriods M.count) : S → ℂ :=
  fun x => q.m x - principal d p x

theorem principal_mem : principal d p ∈ harmonicSpace d.disks := d.mem _

variable (r : Restriction d q p)

include r in
theorem weak_integrable (z : Parts) :
    Integrable (fun x => ⟪q.m x,d.field z x⟫) m := by
  let f := fun x => 2 * ⟪q.m x,d.field z x⟫
  have h : IntegrableOn f (⋃ k, (q.strip k).region) m :=
    integrableOn_finite_iUnion.mpr fun k => (r.piece k z).1
  refine ((h.integrable_indicator (MeasurableSet.iUnion fun k =>
    (q.strip k).measurable)).const_mul (1/2:ℝ)).congr ?_
  filter_upwards [q.outside] with x hx
  by_cases e : x ∈ ⋃ k, (q.strip k).region
  · rw [Set.indicator_of_mem e]
    unfold f
    ring
  · rw [Set.indicator_of_not_mem e,hx e,inner_zero_left,mul_zero]

variable [CompactSpace S] [BorelSpace S]
include r

theorem weak_harmonic (b : CanonicalBasis a d.disks)
    {w : S → ℂ} (hw : w ∈ harmonicSpace d.disks) :
    Integrable (fun x => ⟪q.m x,w x⟫) m := by
  letI := b.finite
  obtain ⟨z,rfl⟩ := d.span _ b.dimension d.mem hw
  exact weak_integrable r z

theorem average_pairing (z : Parts) :
    productL m q.m (d.field z) = productL m (principal d p) (d.field z) := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [r.pairing,principal,d.pairing]
  exact (Averages.duality _ _).symm

theorem orthogonal (b : CanonicalBasis a d.disks)
    {w : S → ℂ} (hw : w ∈ harmonicSpace d.disks) :
    Integrable (fun x => ⟪residual d q p x,w x⟫) m ∧
    productL m (residual d q p) w = 0 := by
  letI := b.finite
  obtain ⟨z,rfl⟩ := d.span _ b.dimension d.mem hw
  have h := weak_integrable r z
  have t : Integrable (fun x => ⟪principal d p x,d.field z x⟫) m :=
    ((d.continuous_field p.periods.tangent).inner (d.continuous_field z)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  constructor
  · simp only [residual,inner_sub_left]
    exact h.sub t
  · simp only [productL,residual,inner_sub_left]
    rw [integral_sub h t,sub_eq_zero]
    exact average_pairing r z

#print axioms orthogonal
end ProjectionLaw
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
