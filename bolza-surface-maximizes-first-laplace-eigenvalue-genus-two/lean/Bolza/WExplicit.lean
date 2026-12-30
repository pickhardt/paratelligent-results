import WDrop

/-! # Recovering the two real triples by Hermitian pairing -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
namespace Quadratics
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q)
    (form : ∀ y, Weight.AnalyticSection p m.phase (t.eval y))
    (s : SectorScalars q) (l : SixDisks q)
    (hl : 0 ≤ q.res.lam 0) {σ : Measure X} (y : Q)
    (g : ConformalChange (area ν) σ (t.eval y))
    (ht : 0 < ‖y‖) {r : X → ℂ → X}

local notation "M" => m.marking c h t form s l hl y g

open scoped InnerProductSpace
def imagPart (i : Fin 3) := (⟪m.column t i, y⟫_ℂ).im
def realPart (i : Fin 3) := (⟪m.column t i, y⟫_ℂ).re

include c h in
theorem recover {v w : First.V} (e : ∀ x, t.eval y x = Deformation.combine v w (m.row t x)) :
    m.imagPart t y = v ∧ m.realPart t y = w := by
  let k : Fin 3 → ℂ := fun i => (w i : ℂ) + (v i : ℂ)*Complex.I
  have H : y = ∑ i, k i • m.column t i := by
    apply t.injective
    apply Lp.ext
    change (t.realize y : X → ℂ) =ᵐ[area ν] (t.realize _ : X → ℂ)
    filter_upwards [t.rep y,t.rep (∑ i, k i • m.column t i)] with x h₁ h₂
    rw [h₁,h₂,e,Weight.Periods.eval,map_sum,star_sum,Finset.mul_sum,Deformation.combine]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,star_mul',row,point,Weight.Periods.eval]
    simp [k,Complex.star_def]
    ring
  have z (i : Fin 3) : ⟪m.column t i, y⟫_ℂ = k i := by
    rw [H]
    exact (m.column_orthonormal c h t).inner_right_fintype k i
  constructor <;> funext i <;> simp [imagPart,realPart,z,k]

include c h in
theorem split_norm :
    ‖y‖^2 = First.sq (m.imagPart t y) + First.sq (m.realPart t y) := by
  obtain ⟨v,w,e,f⟩ := m.coordinates c h t y
  obtain ⟨a,b⟩ := m.recover c h t y f
  rw [a,b,e]

theorem marking_im :
    (M).v = m.imagPart t y :=
  (m.recover c h t y (m.coordinates c h t y).choose_spec.choose_spec.2).1.symm

omit [CompactSpace X] in
theorem quarter_turn : m.imagPart t (Complex.I • y) = m.realPart t y := by
  funext i
  simp [imagPart,realPart,inner_smul_right]

#print axioms recover
#print axioms split_norm
#print axioms quarter_turn
end Quadratics
end
end Bolza.Quasi.Surface
