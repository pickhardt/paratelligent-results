import QMap

/-! # Smooth comparison from the first Betti number

The period frame already gives surjectivity. Injectivity is equivalent to
an upper bound on the dimension of the quotient. Uniqueness identifies
the integral on every regular cycle, including those outside the frame.
-/
namespace Bolza.Geo.PeriodFrame
open PC PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts SmoothH1
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 15000
variable (a : PeriodFrame)

theorem deRham (bound : BettiBound) : DeRhamExact a.hom := by
  intro α ha
  let b : closed := ⟨α,ha⟩
  let x := exactForms.mkQ b
  refine ⟨a.periods x,fun l => a.every_cycle bound x l,fun h => ?_⟩
  exact (zero_iff b).mp ((a.periods_bijective bound).1 (h.trans (map_zero a.periods).symm))

theorem injective_of_deRham (ex : DeRhamExact a.hom) : Function.Injective a.periods := by
  rw [← LinearMap.ker_eq_bot]
  apply bot_unique
  intro x hx
  obtain ⟨α,rfl⟩ := exactForms.mkQ_surjective x
  obtain ⟨z,hz,potential⟩ := ex α.val α.property
  have e : a.periods (exactForms.mkQ α) = z := a.determined hz
  apply (zero_iff α).mpr
  exact potential (e.symm.trans (LinearMap.mem_ker.mp hx))

theorem deRham_iff : DeRhamExact a.hom ↔ BettiBound := by
  refine ⟨fun h => ?_,a.deRham⟩
  have inj := a.injective_of_deRham h
  refine ⟨Module.Finite.of_injective a.periods inj,?_⟩
  simpa [Ambient] using (LinearMap.finrank_le_finrank_of_injective inj)

#print axioms deRham
#print axioms deRham_iff
end
end Bolza.Geo.PeriodFrame
