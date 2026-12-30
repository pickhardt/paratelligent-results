import Gauge
import RealConformal

/-! Homology in arbitrary integral symplectic bases. Neither the free
homotopy relation nor the orientation of a homeomorphism depends on
these choices. -/
namespace Bolza.Geo
open PeriodHodge PeriodSym.Curve PC.MarkedCycles
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

variable {c : IntegralHomology} (G : Quintic → Gauge)
    {q : Quintic} {f : Quintic.base.Curve ≃ₜ q.Curve}

def IntegralHomology.remark (c : IntegralHomology) (G : Quintic → Gauge) :
    IntegralHomology where
  read p l := (G p).act (c.read p l)
  free p H hc he := congrArg (G p).act (c.free p H hc he)
  natural p q f := by
    obtain ⟨e,h,a⟩ := c.natural p q f
    refine ⟨(G q).adjust (G p) e,(G q).adjust_sign (G p) e h,?_⟩
    intro l hl cl
    rw [a l hl cl,Gauge.adjust_act]

theorem Positive.remark (h : Positive c q f) : Positive (c.remark G) q f := by
  obtain ⟨e,he,a⟩ := h
  refine ⟨(G q).adjust (G Quintic.base) e,(G q).adjust_symp (G Quintic.base) e he,?_⟩
  intro l hl cl
  change (G q).act (c.read q (f ∘ l)) = _
  rw [a l hl cl,Gauge.adjust_act]
  rfl

theorem Positive.unmark (h : Positive (c.remark G) q f) : Positive c q f := by
  obtain ⟨e,he,a⟩ := h
  refine ⟨(G q).inv.adjust (G Quintic.base).inv e,
    (G q).inv.adjust_symp (G Quintic.base).inv e he,?_⟩
  intro l hl cl
  have k := congrArg (G q).inv.act (a l hl cl)
  simp only [IntegralHomology.remark,Gauge.inv_act] at k
  rw [(G q).inv.adjust_act (G Quintic.base).inv, Gauge.inv_act] at k
  exact k

theorem Uniformization.remark {ρ : Point → ℝ} (u : Uniformization ρ c) (G : Quintic → Gauge) :
    Uniformization ρ (c.remark G) := by
  intro a ha b hb e pos
  obtain ⟨q,f,h,s,t⟩ := u a ha b hb e pos
  exact ⟨q,f,h.remark G,s,t⟩

#print axioms IntegralHomology.remark
#print axioms Positive.remark
#print axioms Positive.unmark
#print axioms Uniformization.remark
end
end Bolza.Geo
