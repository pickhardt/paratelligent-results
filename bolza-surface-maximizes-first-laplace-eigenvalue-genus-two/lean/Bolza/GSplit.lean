import GSplitLinear
import GSplitLp
import WGreen

/-! # The Beltrami source term on the marked surface

Write the Beltrami coefficient as a sum of two parts according to
the imaginary and real triples of period coordinates. In the frame
at the original point, inversion fixes the first part and negates
the second. The odd part of the scalar source is exactly twice the
real inner product of these parts. -/
namespace Bolza.Quasi.Surface.Quadratics
open MeasureTheory Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 19000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
    {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q)
    (form : ∀ y, Weight.AnalyticSection p m.phase (t.eval y))
    (s : SectorScalars q) (l : SixDisks q)
    (hl : 0 ≤ q.res.lam 0) {σ : Measure X} (y : Q)
    (g : ConformalChange (area ν) σ (t.eval y)) (ph : m.phase = Poincare.Center.square c)

local notation "M" => m.marking c h t form s l hl y g

include c h form in
theorem eval_cap (x : X) : ‖t.eval y x‖ ≤ 0.535*‖y‖ := by
  rw [Weight.Periods.eval,norm_mul,t.unit,one_mul,norm_star]
  exact m.period_bound c h t form y x

include h in
theorem e_cap :
    ‖ContinuousMap.toLp 2 (area ν) ℝ (m.belSquare c t form y)‖ ≤ 0.535*‖y‖^2 := by
  obtain ⟨v,w,sz,val⟩ := m.coordinates c h t y
  obtain ⟨z,rep,eq⟩ := Green.row_norm (m.orthonormal c h) (m.row t)
    (m.column_rep t) v w (norm_nonneg y) sz
  have hz : (z : X → ℂ) =ᵐ[area ν] t.eval y := rep.trans (ae_of_all _ fun x => (val x).symm)
  have d := Green.norm_squared_bound (m.belSquare c t form y) z (fun _ => rfl)
    hz (m.eval_cap c h t form y)
  rw [eq,mul_assoc,← sq] at d
  exact d

theorem marked_value (x : X) :
    t.eval y x = Deformation.combine (M).v (M).w (m.row t x) :=
  (m.coordinates c h t y).choose_spec.choose_spec.2 x

include ph in
theorem marked_reflection (x : X) :
    inversionPhase q b x ^ 2 * star (t.eval y (inversion q x)) =
      Deformation.combine (M).v (-(M).w) (m.row t x) := by
  rw [m.marked_value c h t form s l hl y g]
  have r := reflected q b (m.row_mirror c h t form ph) x (M).v (M).w 1
  simp only [Complex.ofReal_one,div_one] at r
  rw [r]
  exact Green.reflect_cancel _ _ (inversionPhase_unit q b x)

include ph s l hl g in
theorem reflected_caps (x : X) :
    ‖t.eval y x‖ ≤ 0.535*‖y‖ ∧
    ‖inversionPhase q b x ^ 2 * star (t.eval y (inversion q x))‖ ≤ 0.535*‖y‖ ∧
    ‖t.eval y x + inversionPhase q b x ^ 2 * star (t.eval y (inversion q x))‖ ≤
      2*0.535*Real.sqrt (First.sq (M).v) := by
  refine ⟨m.eval_cap c h t form y x,?_,?_⟩
  · rw [Green.reflect_norm _ _ (inversionPhase_unit q b x)]
    exact m.eval_cap c h t form y _
  · rw [m.marked_reflection c h t form s l hl y g ph,
      m.marked_value c h t form s l hl y g,parity,norm_mul,
      show ‖(2:ℂ)‖ = 2 by norm_num,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Green.even_part_cap _ _ ((M).cap x)) (by norm_num)

include ph in
theorem odd_value (x : X) :
    MassField.part (inversionMap c b) (-1) (m.belSquare c t form y) x =
      (‖Deformation.combine (M).v 0 (m.row t x) + Deformation.combine 0 (M).w (m.row t x)‖^2 -
       ‖Deformation.combine (M).v 0 (m.row t x) - Deformation.combine 0 (M).w (m.row t x)‖^2)/2 := by
  change (2:ℝ)⁻¹ * (‖t.eval y x‖^2 + (-1) * ‖t.eval y (inversion q x)‖^2) = _
  rw [← Green.reflect_norm _ (t.eval y (inversion q x)) (inversionPhase_unit q b x),
    m.marked_reflection c h t form s l hl y g ph,m.marked_value c h t form s l hl y g,
    Green.row_sum (M).v (M).w, Green.row_sub (M).v (M).w]
  ring

include ph in
theorem odd_cap :
    ‖ContinuousMap.toLp 2 (area ν) ℝ
      (MassField.part (inversionMap c b) (-1) (m.belSquare c t form y))‖ ≤
      2*0.535*Real.sqrt (First.sq (M).v)*Real.sqrt (First.sq (M).w) := by
  have sz : Real.sqrt (First.sq (M).w)^2 = First.sq 0 + First.sq (M).w := by
    rw [Real.sq_sqrt (show 0 ≤ First.sq (M).w by unfold First.sq; positivity)]
    simp [First.sq]
  obtain ⟨z,rep,eq⟩ := Green.row_norm (m.orthonormal c h) (m.row t)
    (m.column_rep t) 0 (M).w (Real.sqrt_nonneg _) sz
  have d := Green.odd_squared_bound
    (u:=fun x => Deformation.combine (M).v 0 (m.row t x))
    (MassField.part (inversionMap c b) (-1) (m.belSquare c t form y)) z
    (m.odd_value c h t form s l hl y g ph) rep
    (fun x => Green.even_part_cap (M).v (m.row t x) ((M).cap x))
  rw [eq,← mul_assoc] at d
  exact d

#print axioms e_cap
#print axioms reflected_caps
#print axioms odd_cap
end
end Bolza.Quasi.Surface.Quadratics
