import RealBranch
import RealDensity
import GeoBilinearForms

/-! Measurability of an arbitrary regular differential on the finite chart.
Continuity on the regular locus is intrinsic. No extension of the affine
coefficient to a continuous function on the ambient plane is required. -/
namespace Bolza.Geo.SheetPair
open PC PC.Bilinear MeasureTheory PeriodSym.Curve GeoProducts Set Filter Topology
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000

private abbrev U := ↥({p : ℂ × ℂ | p.2^2 = P p.1 ∧ p.2 ≠ 0} : Set (ℂ × ℂ))

private theorem cont {f : Diff} (h : Regular f) :
    Continuous (fun p : U => f p.val.1 p.val.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨x,y⟩,eq,hy⟩
  change y^2 = P x at eq
  change y ≠ 0 at hy
  let w (z : ℂ) := y * (P z / P x) ^ (1/2:ℂ)
  have ne : P x ≠ 0 := eq ▸ pow_ne_zero 2 hy
  have sq (z : ℂ) : w z ^ 2 = P z := by
    unfold w
    rw [mul_pow,eq,← Complex.cpow_nat_mul,
      show ((2:ℕ):ℂ)*(1/2:ℂ) = 1 by norm_num,Complex.cpow_one,mul_div_cancel₀ _ ne]
  have an : AnalyticAt ℂ P x := by unfold P; fun_prop
  have ws : AnalyticAt ℂ w x := by
    have a : DifferentiableOn ℂ (fun z : ℂ => z^(1/2:ℂ)) Complex.slitPlane :=
      fun _ h => (Complex.hasStrictDerivAt_cpow_const h).hasDerivAt.differentiableAt.differentiableWithinAt
    have s : P x/P x ∈ Complex.slitPlane := by
      rw [div_self ne]
      exact Complex.one_mem_slitPlane
    exact analyticAt_const.mul ((a.analyticAt (Complex.isOpen_slitPlane.mem_nhds s)).comp
      (f := fun z => P z / P x) (x := x) (an.fun_div analyticAt_const ne))
  obtain ⟨G,hG,hg⟩ := h id w x analyticAt_id ws (Eventually.of_forall sq)
  let p : U := ⟨(x,y),eq,hy⟩
  have tx : Tendsto (fun z : U => z.val.1) (𝓝 p) (𝓝 x) :=
    (continuous_fst.comp continuous_subtype_val).continuousAt
  have ty : Tendsto (fun z : U => z.val.2) (𝓝 p) (𝓝 y) :=
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have sn : w x + y ≠ 0 := by simp [w,div_self ne,← two_mul,hy]
  have nz := ((ws.continuousAt.tendsto.comp tx).add ty).eventually (isOpen_ne.mem_nhds sn)
  have e : (fun z : U => f z.val.1 z.val.2) =ᶠ[𝓝 p] (fun z => G z.val.1) := by
    filter_upwards [nz,tx.eventually hg] with z hn hz
    have k : w z.val.1 = z.val.2 := by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ ((sq z.val.1).trans z.property.1.symm) with he|he
      · exact he
      · exact (hn (show w z.val.1 + z.val.2 = 0 by rw [he,neg_add_cancel])).elim
    have b := hz (k.symm ▸ z.property.2)
    simpa only [id_eq,deriv_id,k,one_mul] using b.symm
  exact (show ContinuousAt (fun z : U => G z.val.1) p from hG.continuousAt.tendsto.comp tx).congr e.symm

theorem regular_meas {f : Diff} (h : Regular f) :
    Measurable (fun p : Point => f (abscissa p) (ordinate p)) := by
  let E : Set Point := {p | ordinate p = 0}
  have fin : E.Finite := by
    have fs : {z | P z = 0}.Finite := (Quintic.base.horner.count Quintic.base.simple).1
    apply (Set.Finite.preimage SheetArea.coordinates_injective.injOn
      ((Set.finite_univ (α := Bool)).prod (fs.prod (Set.finite_singleton (0:ℂ))))).subset
    intro p hp
    change ordinate p = 0 at hp
    refine ⟨Set.mem_univ _,?_,hp⟩
    change P (abscissa p) = 0
    rw [← curve_eq,hp,zero_pow (by decide : 2 ≠ 0)]
  letI : MeasurableSingletonClass Point := ⟨SheetArea.singleton⟩
  apply measurable_of_measurable_on_compl_finite E fin
  let g : ↥(Eᶜ) → U := fun p => ⟨(abscissa p,ordinate p),curve_eq _,p.property⟩
  have m : Measurable g :=
    ((SheetArea.pointX.prodMk SheetArea.pointY).comp measurable_subtype_coe).subtype_mk
  exact (cont h).measurable.comp m

#print axioms regular_meas
end
end Bolza.Geo.SheetPair
