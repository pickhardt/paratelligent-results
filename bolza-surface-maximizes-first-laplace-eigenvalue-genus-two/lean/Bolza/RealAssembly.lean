import RealEnergy
import RealDeRham

/-! Assemble a closed form from its smooth primitive and harmonic
coefficients. Evaluation in the unit frame recovers the original
differential almost everywhere. Only the harmonic terms contribute
to its period vector. -/
namespace Bolza.Geo.Energy
open MeasureTheory PeriodSym.Curve PeriodHodge
open scoped ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

variable {ρ : Point → ℝ} {d : Density ρ} (u : Energy d)

def pair (w : functions) (x y : Weights) : Forms ρ × Forms ρ :=
  (del ρ u.finite w + (d.combine x).val,
   del ρ u.finite (functions.conjugation w) + (d.combine y).val)

theorem eval_pair (w : functions) (x y : Weights) :
    ∀ᵐ p ∂SheetArea.measure ρ, ∀ v : ℂ,
      (u.pair w x y).1 p * v + conj ((u.pair w x y).2 p) * conj v =
        expandForm ρ w x y p v := by
  filter_upwards [Lp.coeFn_add (del ρ u.finite w) (d.combine x).val,
    Lp.coeFn_add (del ρ u.finite (functions.conjugation w)) (d.combine y).val,
    del_pair ρ u.finite w,d.combine_ae x,d.combine_ae y] with p h₁ h₂ hw hx hy
  intro v
  dsimp only [pair]
  rw [h₁,h₂,Pi.add_apply,Pi.add_apply,hx,hy,map_add,expandForm,← hw v]
  ring

theorem pair_periods {r : Reference} (p : r.Canonical) (w : functions) (x y : Weights) :
    (u.smooth p).closed (u.pair w x y) ∧
    (u.smooth p).periods (u.pair w x y) = vector r x + bar (vector r y) := by
  have h := u.components p w (d.combine x) (d.combine y)
  rw [d.combine_period,d.combine_period] at h
  exact h

#print axioms eval_pair
#print axioms pair_periods
end
end Bolza.Geo.Energy
