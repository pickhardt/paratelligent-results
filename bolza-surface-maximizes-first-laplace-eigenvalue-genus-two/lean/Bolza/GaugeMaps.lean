import GaugeHomology

/-! A map of ordinary compactified curves with its action on integral
cycles. Changing the marking on the target changes the period matrix
on the right. The map of curves and its complex structure are fixed. -/
namespace Bolza.Geo
open PeriodHodge PeriodSym.Curve SmoothFields PC.MarkedCycles
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

def CurveMap (ρ : Point → ℝ) (c : IntegralHomology) (ν : Point → ℂ)
    (q : Quintic) (e : Gauge) : Prop :=
  ∃ f : Quintic.base.Curve ≃ₜ q.Curve,
    SmoothMap q f ∧ Conformal ρ (linearPart ν) (antiPart ν) q f ∧
    ∀ l : unitInterval → Quintic.base.Curve, Continuous l → l 1 = l 0 →
      c.read q (f ∘ l) = transpose e.e (c.read Quintic.base l)

namespace CurveMap
variable {ρ : Point → ℝ} {c : IntegralHomology} {ν : Point → ℂ} {q : Quintic} {e : Gauge}

private theorem right (g e : Gauge) (w : Lattice) :
    g.act (transpose e.e w) = transpose (e.comp g.inv).e w := by
  rw [g.adjust_act Gauge.id, Gauge.id_act]
  have t : g.adjust Gauge.id e.e = (e.comp g.inv).e := by
    apply LinearEquiv.ext
    intro u
    rfl
  rw [t]

theorem remark (m : CurveMap ρ c ν q e) (G : Quintic → Gauge)
    (b : G Quintic.base = Gauge.id) : CurveMap ρ (c.remark G) ν q (e.comp (G q).inv) := by
  obtain ⟨f,s,t,h⟩ := m
  refine ⟨f,s,t,?_⟩
  intro l hl cl
  change (G q).act (c.read q (f ∘ l)) =
    transpose _ ((G Quintic.base).act (c.read Quintic.base l))
  rw [b,Gauge.id_act,h l hl cl,right]

theorem unmark {G : Quintic → Gauge} (m : CurveMap ρ (c.remark G) ν q e)
    (b : G Quintic.base = Gauge.id) : CurveMap ρ c ν q (e.comp (G q)) := by
  obtain ⟨f,s,t,h⟩ := m
  refine ⟨f,s,t,?_⟩
  intro l hl cl
  have k := congrArg (G q).inv.act (h l hl cl)
  simp only [IntegralHomology.remark,b,Gauge.id_act,Gauge.inv_act,right] at k
  exact k

#print axioms remark
#print axioms unmark
end CurveMap
end
end Bolza.Geo
