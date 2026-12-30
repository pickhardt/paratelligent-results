import GeoTransportLocal
import GeoTransportPairing
import PeriodLocalization
import PeriodRiseLiftGlobal

/-! From the affine homotopy to the Hodge plane.

The parameter follows the straight segment from 0 to 1. The previous
disk estimate controls the lift throughout this homotopy. In a chart,
the moving loop is a free homotopy in a fixed fiber. The resulting
identity of integral classes precedes the comparison of periods. -/
namespace Bolza.PC
open PeriodHodge MarkedCycles
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace Parameters
variable (a : Parameters)

def affineFiber (u : unitInterval) (p : ℂ × ℂ) : Prop :=
  p.2 ^ 2 = a.poly (u:ℝ) p.1

def along (c : Cycle) (u : unitInterval) : unitInterval → ℂ × ℂ :=
  param c.x (c.moving a (u:ℝ))

theorem along_fiber (c : Cycle) (u r : unitInterval) :
    a.affineFiber u (a.along c u r) :=
  c.moving_equation a (u:ℝ) r r.property

theorem along_closed (c : Cycle) (u : unitInterval) :
    a.along c u 1 = a.along c u 0 :=
  Prod.ext c.closedX (c.moving_closed a (u:ℝ))

theorem along_zero (c : Cycle) : a.along c 0 = param c.x c.y := by
  change param c.x (c.moving a ((0:ℝ):ℂ)) = _
  rw [Complex.ofReal_zero,show c.moving a 0 = c.y from funext (c.moving_zero a)]

theorem along_one (c : Cycle) : a.along c 1 = param c.x (c.moving a 1) := by
  change param c.x (c.moving a ((1:ℝ):ℂ)) = _
  rw [Complex.ofReal_one]

theorem along_joint (c : Cycle) (hc : CircleCycle c) :
    Continuous (Function.uncurry (a.along c)) := by
  have h₁ : Continuous (fun p : unitInterval × unitInterval => ((p.1:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
  have h₂ : Continuous (fun p : unitInterval × unitInterval => (p.2:ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  rw [continuous_iff_continuousAt]
  intro p
  have hu : ‖((p.1:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.1.property.1]
    exact p.1.property.2
  have hj := (c.lift_disk a (hc.small a) _ hu).joint _ p.2.property
  have hx := ContinuousAt.comp (f := fun z : unitInterval × unitInterval => (z.2:ℝ)) (x := p)
    (c.diff _ p.2.property).continuousAt h₂.continuousAt
  have hy := ContinuousAt.comp
    (f := fun z : unitInterval × unitInterval => (((z.1:ℝ):ℂ),(z.2:ℝ))) (x := p)
    hj (h₁.prodMk h₂).continuousAt
  exact hx.prodMk hy

theorem end_regular (c : Cycle) (hc : CircleCycle c) :
    RegularLoop (a.poly 1) c.x (c.moving a 1) := by
  have h := c.lift_disk a (hc.small a) 1 (by simp)
  exact ⟨c.diff,c.smooth,h.cont,c.closedX,h.closed,h.equation,h.nonzero⟩

#print axioms along_joint
end Parameters

namespace Fixed
variable {S X : Type}

/-- Local constancy in the affine chart, initial homology coordinates,
and the de Rham comparison in the intrinsic coordinates of the last fiber.
The endpoint marking acts on H¹, so its transpose acts on cycle coordinates. -/
structure Transport (atlas : Atlas S X) (s : S) (a : Parameters) (γ : Fin 4 → Lattice) where
  mark : unitInterval → (unitInterval → ℂ × ℂ) → Lattice
  charts : ∀ u, Nonempty (Chart a.affineFiber mark u)
  initial : ∀ i, mark 0 (param (circles i).x (circles i).y) = γ i
  finalFiber : DeRham (a.poly 1) a.RegularForm (atlas.cohom (atlas.forget s)).hol
  terminal : ∀ c : unitInterval → ℂ × ℂ, Continuous c → c 1 = c 0 →
    (∀ r, a.affineFiber 1 (c r)) →
    finalFiber.cycle c = transpose (atlas.mark s) (mark 1 c)

namespace Transport
variable {atlas : Atlas S X} {s : S} {a : Parameters} {γ : Fin 4 → Lattice}
    (d : Transport atlas s a γ)

theorem preserved (c : Cycle) (hc : CircleCycle c) (u : unitInterval) :
    d.mark u (a.along c u) = d.mark 0 (param c.x c.y) := by
  rw [← a.along_zero c]
  exact MarkedCycles.constant d.charts (a.along c) (a.along_joint c hc)
    (a.along_closed c) (a.along_fiber c) u 0

theorem end_cycle (i : Fin 4) :
    d.finalFiber.cycle (param (circles i).x ((circles i).moving a 1)) =
      transpose (atlas.mark s) (γ i) := by
  have hc : Continuous (a.along (circles i) 1) :=
    (a.along_joint _ (circles_round i)).comp
      (show Continuous (fun t : unitInterval => ((1:unitInterval),t)) from
        continuous_const.prodMk continuous_id)
  rw [← a.along_one, d.terminal _ hc (a.along_closed _ _) (a.along_fiber _ _),
    d.preserved _ (circles_round i),d.initial]

include d in
theorem carries (compare : ∀ v i, periods (atlas.reference v) i =
    ∑ k : Fin 4, (γ i k : ℂ) * v k) : Carries a (atlas.periods s) := by
  intro f hf
  let v := d.finalFiber.form f
  refine ⟨atlas.coordinate s v,(atlas.mem s v).mpr (d.finalFiber.hodge f hf),?_⟩
  intro i
  change periods (atlas.reference (Change.complexify (atlas.mark s) v)) i = _
  rw [compare,dual,← d.end_cycle i]
  exact d.finalFiber.integrate f hf _ _ (a.end_regular _ (circles_round i))

#print axioms preserved
#print axioms end_cycle
#print axioms carries
end Transport
end Fixed
end
end Bolza.PC
