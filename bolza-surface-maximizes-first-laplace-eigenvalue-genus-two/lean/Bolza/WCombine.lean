import WCorrection
import WImproved

/-! # Combining the anisotropic and averaged estimates -/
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
local notation "D" => m.samples c h s l

variable [IsProbabilityMeasure σ] (change : Change p r (t.eval y) g.u) (target : Calculus σ r)

include c h form s l hl g ht change target in
theorem compare {T a : ℝ} (hb : ‖y‖ ≤ T) (hT : T ≤ 0.04) (ha : 0 ≤ a) (hu : a ≤ 0.0648)
    (budget : a*(1+0.37*T^2) ≤ (Paired.gain-Paired.newLoss*T^2)*(1-0.287*T^2))
    (fix : m.visible t y < 2.981*‖y‖^2 → m.HasCorrection c h t form s l hl y g ht (r:=r)) :
    Tube.firstGap σ r - Tube.firstGap ν p ≤ -a*‖y‖^2 := by
  have size := hb.trans hT
  rcases lt_or_ge (m.visible t y) (2.981*‖y‖^2) with e|e
  · have small : Real.sqrt (First.sq (M).v) < 2.981*‖y‖^2 := by
      rw [m.marking_im c h t form s l hl y g]
      exact e
    have lim : Real.sqrt (First.sq (M).v) < 3.2*‖y‖^2 := by
      linarith only [small,sq_nonneg ‖y‖]
    obtain ⟨f,n,F,u⟩ := fix e
    have samples : f.Sampling := by
      intro x
      rw [F]
      exact (M).sample x
    have pair (x : X) : ‖f.energy.m x + f.energy.n x‖ ≤ 3.424*‖y‖ := by
      apply (M).pair ht lim
      have nz : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      rw [mul_add,← f.energy.bel,n,mul_div_cancel₀ _ nz]
      exact parity _ _ _
    have split := (M).size
    have ev := Real.sq_sqrt (show 0 ≤ First.sq (M).v by unfold First.sq; positivity)
    have ew := Real.sq_sqrt (show 0 ≤ First.sq (M).w by unfold First.sq; positivity)
    rw [← ev,← ew] at split
    have bounds := q.enclosure c
    rw [← q.first] at bounds ⊢
    obtain ⟨mass,lo,hi,z⟩ :=
      f.bound samples u ht size pair (Real.sqrt_nonneg _) split lim bounds.1 bounds.2
    exact Paired.improved ht.le hb hT (Real.sqrt_nonneg _) small split lo hi z ha budget
  · have z := m.directional c h t form s l y g ht change target size
    linarith only [z,e,mul_le_mul_of_nonneg_right hu (sq_nonneg ‖y‖),sq_nonneg ‖y‖]

#print axioms compare
end Quadratics
end
end Bolza.Quasi.Surface
