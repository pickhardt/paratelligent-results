import RPrimitive

/-! # Affine evaluation of closed-arc integrals

Each exceptional fiber contributes at most countably many isolated
visits. At a nonisolated visit the derivative of the potential vanishes
because it takes the same value along a sequence of nearby times. -/
namespace Bolza.Geo.Natural
open MeasureTheory Set Filter Topology PeriodHodge
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 17000

variable {q : Quintic} {f : ℂ → ℂ} {γ : ℝ → q.Curve}

def ordinateOf (q : Quintic) : q.Curve → ℂ
  | none => 0
  | some z => z.val.2

def affineIntegrand (q : Quintic) (f : ℂ → ℂ) (γ : ℝ → q.Curve) (t : ℝ) : ℂ :=
  deriv (q.xCoord ∘ γ) t * f (q.xCoord (γ t)) / ordinateOf q (γ t)

private theorem repeated_ae {T : Type} (g : ℝ → T) (p : T) :
    ∀ᵐ t : ℝ, g t = p → ∃ᶠ u in 𝓝[≠] t, g u = p := by
  let S := {t : ℝ | g t = p ∧ ¬ ∃ᶠ u in 𝓝[≠] t, g u = p}
  have iso (t : ℝ) (ht : t ∈ S) : ({t} : Set ℝ) ∈ 𝓝[S] t := by
    have ne := not_frequently.mp ht.2
    rw [eventually_nhdsWithin_iff] at ne
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [ne] with u hu hS
    by_contra no
    exact hu no hS.1
  obtain ⟨s,_,sc,inc⟩ := TopologicalSpace.countable_cover_nhdsWithin (f:=fun t => {t}) iso
  have small := sc.mono (show S ⊆ s by simpa using inc)
  rw [ae_iff]
  exact measure_mono_null (fun t ht => show t ∈ S from _root_.not_imp.mp ht) (small.measure_zero volume)

theorem Potentials.ordinary_formula (A : Potentials q f) (h : Arc γ) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (ne : ordinateOf q (γ t) ≠ 0) :
    A.onArc γ t = affineIntegrand q f γ t := by
  cases e : γ t with
  | none => exact (ne (by rw [e];rfl)).elim
  | some z =>
    have hn : z.val.2 ≠ 0 := by rw [e] at ne; exact ne
    obtain ⟨φ,x,hφ,dx,_,eq⟩ := h t ht
    have c : φ (x t) = some z := eq.eq_of_nhds.symm.trans e
    obtain ⟨Φ,hΦ,hx⟩ := A.regular z hn
    have ee : A.F (γ t) ∘ γ =ᶠ[𝓝 t] Φ ∘ (q.xCoord ∘ γ) := by
      rw [e]
      filter_upwards [(dx t ht).continuousAt.eventually (hx φ (x t) hφ c),eq] with u hu eu
      rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,eu]
      exact hu
    have diff : DifferentiableAt ℝ (q.xCoord ∘ γ) t :=
      ((hφ.differentiable (by rw [c]; simp)).comp t (dx t ht)).congr_of_eventuallyEq
        (eq.fun_comp _)
    have df : HasDerivAt Φ (f z.val.1 / z.val.2) ((q.xCoord ∘ γ) t) := by
      rw [Function.comp_apply,e];exact hΦ
    have k := (df.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t diff.hasDerivAt
    rw [onArc,ee.deriv_eq,k.deriv,affineIntegrand,e]
    change deriv (q.xCoord ∘ γ) t * (f z.val.1 / z.val.2) =
      deriv (q.xCoord ∘ γ) t * f z.val.1 / z.val.2
    rw [mul_div_assoc]

theorem Potentials.affine_ae (A : Potentials q f) (h : Arc γ) :
    A.onArc γ =ᵐ[volume.restrict (Ioc (0:ℝ) 1)] affineIntegrand q f γ := by
  let bad : Set q.Curve := insert none ((fun x => q.aff (x,0)) '' {x | q.f x = 0})
  have fin : bad.Finite := (((q.horner.count q.simple).1).image _).insert none
  have rep : ∀ᵐ t : ℝ, ∀ p ∈ bad, γ t = p → ∃ᶠ u in 𝓝[≠] t, γ u = p :=
    (ae_ball_iff fin.countable).mpr (fun p _ => repeated_ae γ p)
  filter_upwards [ae_restrict_of_ae rep,ae_restrict_mem measurableSet_Ioc] with t r ht
  by_cases ne : ordinateOf q (γ t) ≠ 0
  · exact A.ordinary_formula h (Ioc_subset_Icc_self ht) ne
  have zero := not_ne_iff.mp ne
  have mem : γ t ∈ bad := by
    cases e : γ t with
    | none => exact mem_insert _ _
    | some z =>
      rw [e] at zero
      change z.val.2 = 0 at zero
      refine mem_insert_of_mem _ ⟨z.val.1,?_,?_⟩
      · change q.f z.val.1 = 0
        rw [← z.property,zero]; norm_num
      · rw [← zero];exact q.aff_eq _ z.property
  rw [affineIntegrand,zero,div_zero,onArc]
  apply deriv_zero_of_frequently_const (c:=A.F (γ t) (γ t))
  exact (r _ mem rfl).mono (fun u e => congrArg (A.F (γ t)) e)

def AffinePeriods (hom : IntegralHomology) (paths : ∀ q, Paths q) : Prop :=
  ∀ (q : Quintic) (j : Fin 2) (γ : ℝ → q.Curve), Arc γ → γ 1 = γ 0 →
    (∫ t in Ioc (0:ℝ) 1, affineIntegrand q (fun x => x^j.val) γ t) =
      ∑ i, (hom.read q (fun t => γ t) i : ℂ) * (paths q).period (fun z => z^j.val) i

variable {hom : IntegralHomology} {paths : ∀ q, Paths q}

theorem MonicPrimitives.affine (m : MonicPrimitives hom paths) : AffinePeriods hom paths := by
  intro p j l hl e
  obtain ⟨A,pr⟩ := m p j
  exact (integral_congr_ae (A.affine_ae hl)).symm.trans (pr _ hl e)

theorem AffinePeriods.with_potentials (h : AffinePeriods hom paths)
    (pot : ∀ (p : Quintic) (i : Fin 2), Nonempty (Potentials p (fun x => x^i.val))) :
    MonicPrimitives hom paths := by
  intro p i
  obtain ⟨A⟩ := pot p i
  refine ⟨A,fun l hl e => ?_⟩
  exact (integral_congr_ae (A.affine_ae hl)).trans (h p i l hl e)

#print axioms Potentials.affine_ae
#print axioms AffinePeriods.with_potentials
end
end Bolza.Geo.Natural
