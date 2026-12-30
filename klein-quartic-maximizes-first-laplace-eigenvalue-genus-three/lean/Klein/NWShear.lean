import NWFrame
/-! The real collar twist in the surface frame. The pushforward
area formula and the two scalar derivative identities suffice
to recover all entries of the reference variation. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Real Finset Set ComplexTest
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ} {D : Gallery.Readout}

/-- In the axial coordinate, the complex derivatives of
`s + t χ(r) + i r` are `1 - i t χ'(r)/2` and `i t χ'(r)/2`.
Reversing the frame conjugates their ratio. -/
def Axial.dilatation (B : Axial) (rate t : ℝ) : ℂ :=
  let z := (t:ℂ) * (B.sign * Complex.I * rate / 2)
  ((B.c:ℂ) + Complex.I * B.s)^2 * (z / (1-z))

theorem Axial.velocity (B : Axial) (rate : ℝ) :
    HasDerivAt (B.dilatation rate) (B.field rate) 0 := by
  have v : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_one] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (hasDerivAt_id' (0:ℝ))
  let c := (B.sign * Complex.I * rate / 2)
  have t := v.mul_const c
  have u := t.div (t.const_sub (1:ℂ)) (by simp)
  simpa [dilatation,field,c] using u.const_mul (((B.c:ℂ) + Complex.I * B.s)^2)

structure Shear (a : Triangulation H μ ν g) (M : Glass.Mirrors g D) where
  strip : ∀ k, Strip μ (M.collar k)
  disjoint : Pairwise fun k l => Disjoint (strip k).region (strip l).region
  axes : Fin M.count → ℝ × ℝ → Axial
  inChart : ∀ k, ∀ᵐ p ∂rectangle (M.collar k),
    (strip k).chart p ∈ (strip k).region ∧ (strip k).coord ((strip k).chart p) = p
  realRate : ∀ k, ∀ᵐ p ∂rectangle (M.collar k),
    (((M.collar k).rate p.2).re : ℂ) = (M.collar k).rate p.2
  jets : ∀ k, ∀ i : I, ∀ᵐ p ∂rectangle (M.collar k),
    let dx := a.eval.dx a.projected ((strip k).chart p) i
    let dy := a.eval.dy a.projected ((strip k).chart p) i
    (M.sectionAt k i).x p.1 p.2 = (axes k p).x ((M.collar k).density p.2) dx dy ∧
    (M.sectionAt k i).y p.1 p.2 = (axes k p).y ((M.collar k).density p.2) dx dy

namespace Shear
variable {w : Gallery.Collar g} (f h : Gallery.Solution w)

def localCurrent (p : ℝ × ℝ) := -(w.rate p.2 * (f.flow h.dual).P p.1 p.2)

theorem finite : Integrable (localCurrent f h) (rectangle w) := by
  have c : Continuous (localCurrent f h) :=
    ((w.smooth.comp continuous_snd).mul (f.regular h.dual)).neg
  unfold rectangle
  rw [Measure.prod_restrict]
  have t : IntegrableOn (localCurrent f h) (Icc 0 w.L ×ˢ Icc 0 w.R) (volume.prod volume) :=
    c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact t.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem integrate :
    (∫ p, localCurrent f h p ∂rectangle w) = (f.flow h.dual).shear := by
  rw [rectangle,integral_prod_symm _ (finite f h)]
  change (∫ r in Ioc 0 w.R, ∫ s in Ioc 0 w.L, -(w.rate r * (f.flow h.dual).P s r)) =
    -(∫ r in (0:ℝ)..w.R, w.rate r * ∫ s in (0:ℝ)..w.L, (f.flow h.dual).P s r)
  simp only [intervalIntegral.integral_of_le w.width.le,intervalIntegral.integral_of_le w.length.le,
    integral_neg, integral_const_mul]

variable {a : Triangulation H μ ν g} {M : Glass.Mirrors g D} (q : Shear a M)

/-- Zero extension of the infinitesimal shears on the disjoint strips. -/
def m (x : S) : ℂ := ∑ k, (q.strip k).region.indicator (fun y =>
  let p := (q.strip k).coord y
  (q.axes k p).field ((M.collar k).rate p.2).re) x

theorem outside : ∀ᵐ x ∂μ, x ∉ ⋃ k, (q.strip k).region → q.m x = 0 := by
  refine Filter.Eventually.of_forall fun x hx => ?_
  exact sum_eq_zero fun k _ => Set.indicator_of_not_mem
    (fun h => hx (Set.mem_iUnion.mpr ⟨k,h⟩)) _

theorem localField (k : Fin M.count) :
    ∀ᵐ p ∂rectangle (M.collar k),
      q.m ((q.strip k).chart p) = (q.axes k p).field ((M.collar k).rate p.2).re := by
  filter_upwards [q.inChart k] with p hp
  unfold m
  rw [sum_eq_single k,Set.indicator_of_mem hp.1]
  · simp only [hp.2]
  · intro l _ hl
    exact Set.indicator_of_not_mem (Set.disjoint_left.mp (q.disjoint hl.symm) hp.1) _
  · simp

theorem localDerivative (k : Fin M.count) :
    ∀ᵐ p ∂rectangle (M.collar k), HasDerivAt
      ((q.axes k p).dilatation ((M.collar k).rate p.2).re) (q.m ((q.strip k).chart p)) 0 := by
  filter_upwards [q.localField k] with p hp
  rw [hp]
  exact Axial.velocity _ _

theorem on_strip (i j : I) (k : Fin M.count) :
    IntegrableOn (fun x => a.point i j x (q.m x)) (q.strip k).region μ ∧
      (∫ x in (q.strip k).region, a.point i j x (q.m x) ∂μ) =
        ((M.sectionAt k i).flow (M.sectionAt k j).dual).shear := by
  rw [← integrate]
  refine (q.strip k).pullback _ _ (finite _ _) ?_
  filter_upwards [q.localField k,q.realRate k,q.jets k i,q.jets k j] with p hp ht hi hj
  simp only [localCurrent, Gallery.Solution.flow, Gallery.Solution.dual, hp, hi.1, hi.2, hj.1, hj.2,
    point,linearEntry,LinearMap.coe_mk,AddHom.coe_mk,Axial.contraction,ht]

theorem integrable (i j : I) :
    Integrable (fun x => a.point i j x (q.m x)) μ := by
  have h : IntegrableOn (fun x => a.point i j x (q.m x)) (⋃ k, (q.strip k).region) μ :=
    integrableOn_finite_iUnion.mpr fun k => (q.on_strip i j k).1
  refine (h.integrable_indicator (MeasurableSet.iUnion fun k =>
    (q.strip k).measurable)).congr ?_
  filter_upwards [q.outside] with x hx
  by_cases e : x ∈ ⋃ k, (q.strip k).region
  · exact Set.indicator_of_mem e _
  · rw [Set.indicator_of_not_mem e]
    simp only [hx e,map_zero]

theorem variation (i j : I) :
    HasDerivAt (M.deformation i.val j.val) (a.variation q.m i.val j.val) 0 := by
  have ht : ∀ᵐ x ∂μ, x ∉ ⋃ k, (q.strip k).region → a.point i j x (q.m x) = 0 := by
    filter_upwards [q.outside] with x hx
    intro h
    rw [hx h,map_zero]
  rw [a.entry, ← setIntegral_eq_integral_of_ae_compl_eq_zero ht,
    integral_fintype_iUnion (fun k => (q.strip k).measurable) q.disjoint
      (fun k => (q.on_strip i j k).1),
    sum_congr rfl (fun k _ => (q.on_strip i j k).2)]
  exact M.variation _ _

#print axioms localDerivative
#print axioms integrable
#print axioms variation
end Shear
end
end Klein.Stability.Tiles.Triangulation
