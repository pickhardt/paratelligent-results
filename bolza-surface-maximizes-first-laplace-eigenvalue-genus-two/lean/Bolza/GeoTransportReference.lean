import GeoReferenceRead

/-! Recover integral cycle coordinates from the two reference differentials.
The integer hypothesis matters. It makes evaluation commute with complex
conjugation, so the same two equations determine all four Hodge periods. -/
namespace Bolza.Geo.Reference
open PC PeriodHodge
noncomputable section
set_option maxHeartbeats 900000
variable (r : Reference)

theorem cycles_unique (δ : Curves) (test : ∀ j : Fin 2, ∀ i : Fin 4,
    evaluate δ (r.raw j) i = (circles i).period j.val 0) : δ = r.γ := by
  let q : Reference := ⟨δ,r.raw,test⟩
  have agree (v : Ambient) : evaluate δ v = evaluate r.γ v := by
    rw [← r.undo v, r.readings]
    exact q.readings (r.marking v)
  funext i k
  have h := congrFun (agree (Pi.single k 1)) i
  simpa [evaluate,Pi.single_apply] using h

#print axioms cycles_unique
end
end Bolza.Geo.Reference
