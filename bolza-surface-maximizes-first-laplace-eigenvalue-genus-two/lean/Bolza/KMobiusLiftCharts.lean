import KMobiusLiftCore

/-! # Continuity in the two projective patches

At a zero of the second coordinate, the first one is nonzero. We
normalize by it and apply continuity in the reciprocal chart. Everywhere
else normalization by the second coordinate gives the affine chart.
-/
namespace Bolza.Geo.Mobius
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable (P : Quintic) (x y w : ℂ)

theorem out_front : out P x 1 w = P.aff (x,w) := by simp [out]
theorem out_back : out P 1 y w = P.inf (y,w) := by simp [out,Quintic.inf]
theorem form_front : form P x 1 = P.f x := by simp [form]
theorem form_back : form P 1 y = P.rev y := by simp [form,Quintic.rev]

theorem normalize_front (hy : y ≠ 0) :
    out P x y w = P.aff (x/y,w/y^3) ∧ form P x y / y^6 = P.f (x/y) := by
  rw [out,if_neg hy,form,mul_div_cancel_left₀ _ (pow_ne_zero _ hy)]
  exact ⟨rfl,rfl⟩

theorem normalize_back (hx : x ≠ 0) :
    out P x y w = P.inf (y/x,w/x^3) ∧ form P x y / x^6 = P.rev (y/x) := by
  have a := out_scale P x y w x⁻¹ (inv_ne_zero hx)
  have b := form_scale P x y x⁻¹ (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,out_back] at a
  rw [mul_inv_cancel₀ hx,form_back,inv_pow,mul_comm _ (form P x y)] at b
  rw [inv_pow] at a
  simpa only [div_eq_mul_inv] using And.intro a.symm b.symm

theorem project_out (eq : w^2 = form P x y) :
    abscissa P (out P x y w) = project x y := by
  by_cases hy : y = 0
  · simp [out,project,abscissa,hy]
  have e : (w/y^3)^2 = P.f (x/y) := by
    rw [div_pow,← pow_mul,eq]
    exact (normalize_front P x y w hy).2
  rw [(normalize_front P x y w hy).1,P.aff_eq _ e,abscissa,project,if_neg hy]

theorem out_continuous {Z : Type} [TopologicalSpace Z] {X Y W : Z → ℂ}
    (cx : Continuous X) (cy : Continuous Y) (cw : Continuous W)
    (nz : ∀ z, X z ≠ 0 ∨ Y z ≠ 0) (eq : ∀ z, W z ^ 2 = form P (X z) (Y z)) :
    Continuous (fun z => out P (X z) (Y z) (W z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rcases nz z with hx|hy
  · let F := fun t => (Y t/X t,W t/X t^3)
    have cont : ContinuousAt F z := (cy.continuousAt.div cx.continuousAt hx).prodMk
      (cw.continuousAt.div (cx.continuousAt.pow 3) (pow_ne_zero 3 hx))
    have inn : ∀ᶠ t in 𝓝 z, F t ∈ Quintic.locusOf P.rev := by
      filter_upwards [cx.continuousAt.eventually_ne hx] with t ht
      change (W t / X t^3)^2 = P.rev (Y t / X t)
      rw [div_pow,← pow_mul,eq]
      exact (normalize_back P (X t) (Y t) (W t) ht).2
    have e : ContinuousAt (P.inf ∘ F) z :=
      (P.inf_continuous _ inn.self_of_nhds).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within F cont inn)
    refine e.congr_of_eventuallyEq ?_
    filter_upwards [cx.continuousAt.eventually_ne hx] with t ht
    exact (normalize_back P (X t) (Y t) (W t) ht).1
  · let F := fun t => (X t/Y t,W t/Y t^3)
    have cont : ContinuousAt F z := (cx.continuousAt.div cy.continuousAt hy).prodMk
      (cw.continuousAt.div (cy.continuousAt.pow 3) (pow_ne_zero 3 hy))
    have inn : ∀ᶠ t in 𝓝 z, F t ∈ Quintic.locusOf P.f := by
      filter_upwards [cy.continuousAt.eventually_ne hy] with t ht
      change (W t / Y t^3)^2 = P.f (X t / Y t)
      rw [div_pow,← pow_mul,eq]
      exact (normalize_front P (X t) (Y t) (W t) ht).2
    have e : ContinuousAt (P.aff ∘ F) z :=
      (P.aff_continuous _ inn.self_of_nhds).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within F cont inn)
    refine e.congr_of_eventuallyEq ?_
    filter_upwards [cy.continuousAt.eventually_ne hy] with t ht
    exact (normalize_front P (X t) (Y t) (W t) ht).1

#print axioms out_continuous
end
end Bolza.Geo.Mobius
