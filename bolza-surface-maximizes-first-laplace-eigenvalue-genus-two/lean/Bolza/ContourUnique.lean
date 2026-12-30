import Natural

/-! Primitive independence of the raw contour integral. A smooth
homeomorphism can carry a source contour through ramification points.
On a punctured neighborhood in the source every target point is regular
after excluding finitely many abscissae. Continuity of the two derivatives
then identifies their values at the center as well. -/
namespace Bolza.Geo.Natural.Potentials
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge Filter Topology Quintic
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 1600000
variable {q : Quintic} {g : ℂ → ℂ} (A B : Potentials q g)
    (f : base.Curve ≃ₜ q.Curve) (sm : SmoothMap q f)

private theorem regular_near (p : Point) (hp : P (abscissa p) ≠ 0) :
    ∀ᶠ s in 𝓝[≠] (abscissa p), ∃ z : {r : ℂ × ℂ // r.2^2 = q.f r.1},
      z.val.2 ≠ 0 ∧ paramX f p s = some z := by
  let bad : Set q.Curve := insert none ((fun x => q.aff (x,0)) '' {x | q.f x = 0})
  have fin : bad.Finite := (((q.horner.count q.simple).1).image _).insert none
  let seen := (fun r => abscissa (basePoint (f.symm r))) '' bad
  have fs : seen.Finite := fin.image _
  have avoid : (seen \ {abscissa p})ᶜ ∈ 𝓝 (abscissa p) :=
    (fs.diff (t := {abscissa p})).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds avoid,self_mem_nhdsWithin] with s hs ne
  have ok : paramX f p s ∉ bad := by
    intro h
    apply hs
    refine ⟨⟨_,h,?_⟩,ne⟩
    simp only [paramX,Function.comp_apply,Natural.image,Homeomorph.symm_apply_apply,
      Equiv.apply_symm_apply,LocalX.chart]
    rw [basePoint_aff _ (LocalX.equation p hp s)]
    rfl
  cases k : paramX f p s with
  | none => exact (ok (by rw [k]; exact Set.mem_insert _ _)).elim
  | some z =>
    refine ⟨z,?_,rfl⟩
    intro e
    apply ok
    rw [k]
    refine Set.mem_insert_of_mem _ ⟨z.val.1,?_,?_⟩
    · change q.f z.val.1 = 0
      rw [←z.property,e]
      norm_num
    · rw [←e]
      exact q.aff_eq _ z.property

private theorem regular_deriv (γ : ℂ → q.Curve) (s : ℂ) (hs : Param γ s)
    (z : {r : ℂ × ℂ // r.2^2 = q.f r.1}) (hz : z.val.2 ≠ 0) (e : γ s = some z)
    (v : ℂ) : fderiv ℝ (A.F (γ s) ∘ γ) s v =
      g z.val.1 / z.val.2 * fderiv ℝ (q.xCoord ∘ γ) s v := by
  obtain ⟨Φ,hΦ,hx⟩ := A.regular z hz
  have diff := hs.differentiable (by rw [e]; simp)
  have dx : HasDerivAt Φ (g z.val.1 / z.val.2) ((q.xCoord ∘ γ) s) := by
    rw [Function.comp_apply,e]; exact hΦ
  have h := (dx.hasFDerivAt.restrictScalars ℝ).comp _ diff.hasFDerivAt
  rw [e,(hx _ _ hs e).fderiv_eq,h.fderiv]
  exact mul_comm _ _

include sm in
theorem deriv_unique (p : Point) (hp : P (abscissa p) ≠ 0) :
    fderiv ℝ (A.X f p) (abscissa p) = fderiv ℝ (B.X f p) (abscissa p) := by
  let γ := paramX f p
  let t := abscissa p
  have h : Param γ t := paramX_smooth f sm p hp
  have cont (C : Potentials q g) :
      Tendsto (fderiv ℝ (C.F (γ t) ∘ γ)) (𝓝[≠] t) (𝓝 (fderiv ℝ (C.X f p) t)) := by
    have c := ((C.smooth _ _ h).fderiv_right (m := 0) (by simp)).continuousAt
    have eq : C.X f p = C.F (γ t) ∘ γ := by
      rw [show γ t = image f p from paramX_center f p hp]; rfl
    rw [eq]
    exact c.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (cont A) (cont B) ?_
  filter_upwards [regular_near f p hp,(A.coherent _ _ h).filter_mono nhdsWithin_le_nhds,
    (B.coherent _ _ h).filter_mono nhdsWithin_le_nhds,
    (LocalX.analytic p hp).eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
    with s reg ha hb hs
  obtain ⟨z,hz,e⟩ := reg
  have sc : Param γ s := sm ⟨false,s,id,LocalX.root p,analyticAt_id,hs,
    Eventually.of_forall (LocalX.equation p hp)⟩
  rw [ha,hb]
  apply ContinuousLinearMap.ext
  intro v
  exact (A.regular_deriv γ s sc z hz e v).trans (B.regular_deriv γ s sc z hz e v).symm

include sm in
theorem along_unique (v : Cycle) :
    (∫ t in Set.Ioc (0:ℝ) 1, deriv (A.F (along f v t) ∘ along f v) t) =
      ∫ t in Set.Ioc (0:ℝ) 1, deriv (B.F (along f v t) ∘ along f v) t := by
  let ρ : Point → ℝ := fun _ => 1
  have pos : ∀ p, 0 < ρ p := fun _ => one_pos
  rw [← A.along_line f sm ρ pos v,← B.along_line f sm ρ pos v]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change A.form f ρ (visit v t) (speed ρ v t) = B.form f ρ (visit v t) (speed ρ v t)
  rw [form,form,A.deriv_unique B f sm _ (visit_regular v t (Set.Ioc_subset_Icc_self ht))]

#print axioms deriv_unique
#print axioms along_unique
end
end Bolza.Geo.Natural.Potentials
