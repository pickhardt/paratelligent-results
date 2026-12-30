import NXLocal
/-! The zero longitudinal Fourier coefficient on a collar stays
constant on each parallel. Consequently a shear with unit cutoff
drop pairs with the harmonic field by the central period alone. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Real Finset Set ComplexTest
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} {g : ℝ} {D : Gallery.Readout}

theorem dropRate (w : Gallery.Collar g) :
    (∫ t in Ioc 0 w.R, -(w.rate t).re) = 1 := by
  have h : (∫ t in Ioc 0 w.R, w.rate t) = -1 := by
    rw [← intervalIntegral.integral_of_le w.width.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f:=w.cutoff) (fun t ht => w.diff t (by rwa [uIcc_of_le w.width.le] at ht))
        (w.smooth.intervalIntegrable _ _), w.right, w.left, zero_sub]
  have hi : IntegrableOn w.rate (Ioc 0 w.R) :=
    (w.smooth.intervalIntegrable _ _).1
  rw [integral_neg,show (∫ t in Ioc 0 w.R, (w.rate t).re) =
    (∫ t in Ioc 0 w.R, w.rate t).re from Complex.reCLM.integral_comp_comm hi,h]
  simp

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν] [TopologicalSpace S]
  {a : Triangulation H μ ν g} {M : Glass.Mirrors g D}

namespace Restriction
open StripField
variable {d : Seed a} {q : Shear a M} {p : HolomorphicPeriods M.count} (r : Restriction d q p)

theorem convertPoint (k : Fin M.count) (s t : ℝ) (ht : t ∈ Icc 0 (M.collar k).R) :
    flatPoint (s,t) = flat s (r.height k t) := by
  simp [flatPoint,flat,r.height_eq k t ht]

include r
theorem finite (k : Fin M.count) (z : Parts) :
    Integrable (weight (M:=M) (p:=p) k z) (rectangle (M.collar k)) := by
  let w := M.collar k
  let U := Icc 0 w.L ×ˢ Icc 0 w.R
  have c : ContinuousOn (fun y => p.q k z (flatPoint y)) U := by
    refine (p.holo k z).continuousOn.comp
      (by unfold flatPoint; fun_prop : ContinuousOn flatPoint U) ?_
    rintro ⟨s,t⟩ h
    rw [r.convertPoint k s t h.2]
    exact inside _ _
  have j : ContinuousOn (weight (M:=M) (p:=p) k z) U :=
    (Complex.continuous_re.comp (w.smooth.comp continuous_snd)).neg.continuousOn.mul
      (Complex.continuous_re.comp_continuousOn c)
  rw [rectangle,Measure.prod_restrict]
  have i : IntegrableOn (weight (M:=M) (p:=p) k z) U (volume.prod volume) :=
    j.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact i.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem line (k : Fin M.count) (z : Parts) (t : ℝ) (ht : t ∈ Icc 0 (M.collar k).R) :
    (∫ s in Ioc 0 (M.collar k).L, weight (M:=M) (p:=p) k z (s,t)) =
      -((M.collar k).rate t).re * (p.L k * p.mean z k) := by
  simp only [weight,r.convertPoint k _ _ ht,intervalIntegral.integral_const_mul,r.length k,
    ← intervalIntegral.integral_of_le (p.pos k).le]
  have e : (p.data k z).mode (r.height k t) = p.L k * p.mean z k :=
    ((p.data k z).constant (p.pos k) _ (r.narrow k t ht)).trans (p.periods.core k z)
  exact congrArg (fun a => -((M.collar k).rate t).re * a) e

theorem mass (k : Fin M.count) (z : Parts) :
    (∫ y, weight (M:=M) (p:=p) k z y ∂rectangle (M.collar k)) = p.L k * p.mean z k := by
  rw [rectangle,integral_prod_symm _ (r.finite k z)]
  refine (integral_congr_ae (g:=fun t => -((M.collar k).rate t).re * (p.L k * p.mean z k)) ?_).trans ?_
  · exact (show ∀ᵐ t ∂volume.restrict (Ioc 0 (M.collar k).R),
      (∫ s in Ioc 0 (M.collar k).L, weight (M:=M) (p:=p) k z (s,t)) =
      -((M.collar k).rate t).re * (p.L k * p.mean z k) from
      (ae_restrict_mem measurableSet_Ioc).mono (fun t ht => r.line k z t (Ioc_subset_Icc_self ht)))
  · rw [integral_mul_const,dropRate,one_mul]

theorem piece (k : Fin M.count) (z : Parts) :
    IntegrableOn (fun x => 2 * ⟪q.m x,d.field z x⟫) (q.strip k).region μ ∧
    (∫ x in (q.strip k).region, 2 * ⟪q.m x,d.field z x⟫ ∂μ) = p.L k * p.mean z k := by
  rw [← r.mass k z]
  exact (q.strip k).real_pullback _ _ (r.finite k z) (r.local_pair k z)

theorem pairing (z : Parts) :
    2 * productL μ q.m (d.field z) = Averages.total p.L p.mean z := by
  have hz : ∀ᵐ x ∂μ, x ∉ ⋃ k, (q.strip k).region → 2 * ⟪q.m x,d.field z x⟫ = 0 := by
    filter_upwards [q.outside] with x hx
    intro h
    simp [hx h]
  rw [productL, ← integral_const_mul, ← setIntegral_eq_integral_of_ae_compl_eq_zero hz,
    integral_fintype_iUnion (fun k => (q.strip k).measurable) q.disjoint
      (fun k => (r.piece k z).1)]
  exact sum_congr rfl (fun k _ => (r.piece k z).2)

#print axioms pairing
end Restriction
end
end Klein.Stability.Tiles.Triangulation
