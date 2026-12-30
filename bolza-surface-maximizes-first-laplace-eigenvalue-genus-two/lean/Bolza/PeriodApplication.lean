import PeriodDirect
import PeriodHodgeDeformation
import PeriodHodgeRiemann
import PeriodNormGram
import Chart

/-! Application to the normalized chart. The point of the construction
is to supply the original PeriodData record. In particular, the input
structures below contain no estimate on a transported period or on the
size of the required harmonic representative. -/
namespace Bolza.PC
open PeriodHodge MeasureTheory
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

abbrev normalization := PeriodNorm.normOnPlane

theorem size_lower : 1.42812 ≤ normalization := by
  exact le_trans (by norm_num : (1.42812:ℝ) ≤ 1.4281252) PeriodNorm.normOnPlane_bounds.1.le

/-- The normalization used for these marked forms is literally the
two-sheet integral. Positivity follows from its evaluation. -/
structure Reference extends TurnData normalization where
  secondKind : SecondKind form
  circles : ∀ i, CircleCycle (cycles i)

def Reference.source (m : Reference) : MonicSource normalization where
  toTurnData := m.toTurnData
  positive := lt_of_lt_of_le (by norm_num) size_lower
  secondKind := m.secondKind

/-- The two forms are read in the marked coordinates by integrating
on the prescribed continuously lifted reference cycles. -/
structure Terminal (m : Reference) (a : Parameters) (L : Plane) where
  form : Fin 2 → Cohom
  hol : ∀ j, form j ∈ L
  integral : ∀ j v, m.periods (form j) v =
    ∫ t in Set.Ioc (0:ℝ) 1, deriv (m.cycles v).x t *
      ((m.cycles v).x t ^ j.val) / (m.cycles v).moving a 1 t

def Terminal.endpoint {m : Reference} {a : Parameters} {L : Plane}
    (b : Terminal m a L) : Endpoint m.source a L where
  circles := m.circles
  lift := fun i => (m.cycles i).diskLift a ((m.circles i).small a)
  form := b.form
  hol := b.hol
  evaluation := b.integral

variable {H U V W B X : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    {d : PeriodHodge.Surface H U V W}

structure Setting (d : PeriodHodge.Surface H U V W) (B X : Type) where
  engine : Engine d
  deformation : d.Deformation B X
  pairing : Riemann deformation.atlas
  torelli : ClassicalTorelli deformation.atlas.cohom
  ref : Reference

namespace Setting
variable (p : Setting d B X)

def base := p.deformation.atlas.forget p.deformation.base

def represents (x : X) (t : ℝ) : Prop :=
  ∃ h : H, ‖h‖ = t ∧ p.deformation.atlas.forget (p.deformation.deform h) = x

theorem atZero (x : X) (h : p.represents x 0) : x = p.base := by
  obtain ⟨u,hu,e⟩ := h
  rw [norm_eq_zero.mp hu] at e
  exact e.symm.trans (p.deformation.zero p.torelli)

variable [CompleteSpace U]

def data (s : B) {a : Parameters}
    (t : Terminal p.ref a (p.deformation.atlas.periods s)) :
    PeriodData (p.represents (p.deformation.atlas.forget s)) :=
  p.engine.data p.ref.source.monic a (p.deformation.realization.marking p.torelli)
    s size_lower (p.pairing.cup s)
      (t.endpoint.plane d size_lower (p.pairing.cup s) (p.deformation.atlas.rank s))

theorem cover (s : B) {a : Parameters}
    (t : Terminal p.ref a (p.deformation.atlas.periods s)) :
    ∃ h : H, ‖h‖ < 0.033 ∧
      p.deformation.atlas.forget (p.deformation.deform h) = p.deformation.atlas.forget s := by
  obtain ⟨_,_,b,h,c,e⟩ := (p.data s t).cover
  exact ⟨h,c.trans_lt b,e⟩

/-- The chart records absolute values. The complex phases are unrestricted. -/
structure ChartAt (x : X) (q : Box) where
  b : ℂ
  c : ℂ
  e : ℂ
  hb : ‖b‖ ≤ q.b
  hc : ‖c‖ ≤ q.c
  he : ‖e‖ ≤ q.e
  s : B
  point : p.deformation.atlas.forget s = x
  forms : ∀ (hb' : ‖b‖ ≤ 0.045) (hc' : ‖c‖ ≤ 0.064) (he' : ‖e‖ ≤ 0.0135),
    Terminal p.ref ⟨b,c,e,hb',hc',he'⟩ (p.deformation.atlas.periods s)

/-- The result type and the box agree with Bolza.Inputs.periods. -/
def periods {q : X → Box} {gap : X → ℝ}
    (charts : ∀ x, 3.838886 ≤ gap x → (q x).within 0.045 0.064 0.0135 →
      p.ChartAt x (q x))
    (x : X) (hx : 3.838886 ≤ gap x) (box : (q x).within 0.045 0.064 0.0135) :
    PeriodData (p.represents x) := by
  let z := charts x hx box
  exact z.point ▸ p.data z.s (z.forms (z.hb.trans box.1) (z.hc.trans box.2.1) (z.he.trans box.2.2))

#print axioms atZero
#print axioms data
#print axioms cover
#print axioms periods
end Setting
end
end Bolza.PC
