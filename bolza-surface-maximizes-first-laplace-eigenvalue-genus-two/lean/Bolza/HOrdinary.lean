import HRaw
import GExceptional

/-! # Reading the differential in a moving disk -/
namespace Bolza.Crossing
open Filter Topology Metric Tube Poincare Poincare.Center Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 19000

variable {X : Geo.Moduli} (M : Uniformized X)

theorem punctured_regular (o : M.Y.Curve) :
    ∀ᶠ w in 𝓝[≠] (0:ℂ), ∃ a b, b^2 = M.Y.f a ∧ b ≠ 0 ∧ M.cover o w = M.Y.aff (a,b) := by
  let E : Set M.Y.Curve := insert none ((fun z => M.Y.aff (z,0)) '' {z | M.Y.f z = 0})
  have fin : E.Finite := (((M.Y.horner.count M.Y.simple).1).image _).insert _
  obtain ⟨e,a,h⟩ := M.centered.op o
  have inj : Set.InjOn (M.cover o) e.source := h ▸ e.injOn
  have cont : ContinuousAt (M.cover o) 0 := h ▸ e.continuousAt a
  have av : ∀ᶠ w in 𝓝 (0:ℂ), M.cover o w ∉ E \ {o} :=
    cont ((fin.diff (t:={o})).isClosed.isOpen_compl.mem_nhds (by simp [M.centered.center]))
  filter_upwards [av.filter_mono nhdsWithin_le_nhds,
    (eventually_mem_set.mpr (e.open_source.mem_nhds a)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w k u n
  have no : M.cover o w ∉ E := fun l => k ⟨l, fun h' => n (inj u a
    ((show M.cover o w = o from h').trans (M.centered.center o).symm))⟩
  cases e₀ : M.cover o w with
  | none => exact (no (e₀.symm ▸ mem_insert _ _)).elim
  | some p =>
    obtain ⟨⟨a,b⟩,l⟩ := p
    refine ⟨a,b,l,?_,(M.Y.aff_eq _ l).symm⟩
    intro z
    subst b
    apply no
    exact mem_insert_of_mem _ ⟨a,by simpa using l.symm,(M.Y.aff_eq _ l).trans e₀.symm⟩

variable {M} {t : M.Y.Curve → ℂ}
    (charts : AffineCharts M.cover M.Y.f M.Y.aff t)

include charts in
theorem disk_coefficient (o : M.Y.Curve) {w : ℂ} (h : w ∈ ball (0:ℂ) 1)
    {u v : ℂ → ℂ} (hu : AnalyticAt ℂ u w) (hv : AnalyticAt ℂ v w)
    (n : v w ≠ 0) (eq : ∀ᶠ r in 𝓝 w, v r ^ 2 = M.Y.f (u r))
    (loc : ∀ᶠ r in 𝓝 w, M.cover o r = M.Y.aff (u r,v r)) :
    deriv (transition M.centered o w) w * t (M.Y.aff (u w,v w)) = deriv u w / 2 := by
  obtain ⟨Z,y,j,b,d,q,k,s,r,g⟩ := charts _ _ eq.self_of_nhds n
  have c : ∀ᶠ z in 𝓝 w, M.cover (M.cover o w) ((Z ∘ u) z) = M.cover o z := by
    rw [loc.self_of_nhds]
    have a := equal_branch (k.comp hu) hv n s (hu.continuousAt.eventually r) eq
    filter_upwards [loc,a,hu.continuousAt.eventually g] with z l e p
    rw [Function.comp_apply,p,l,show y (u z) = v z from e]
  have key := compare_inverse M.centered o (U:=id) analyticAt_id (j.comp hu) h b c
  rw [deriv_comp _ j.differentiableAt hu.differentiableAt,(hasDerivAt_id w).deriv,mul_one] at key
  change deriv Z (u w) * deriv u w = deriv (transition M.centered o w) w at key
  rw [q,← key]
  field_simp
  ring

#print axioms punctured_regular
#print axioms disk_coefficient
end
end Bolza.Crossing
