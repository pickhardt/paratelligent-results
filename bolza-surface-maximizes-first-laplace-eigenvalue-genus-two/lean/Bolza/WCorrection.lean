import WUniform

/-! # What remains in the corrected trial on the short transverse range -/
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

/-- Only the corrected trial is requested here. Its three identities
specify the reflected coefficient, the density and the correction size. -/
def HasCorrection : Prop :=
  ∃ f : Corrected ((M).metric ht) r ((D).coeff hl)
      (Real.sqrt (First.sq (M).v)) (Real.sqrt (First.sq (M).w)),
    (∀ x, f.energy.n x = Deformation.combine (M).v (-(M).w) ((M).b x) / (‖y‖ : ℂ)) ∧
    (∀ x, f.mass.F x = avg (fun i => ‖(M).b x i‖^2)) ∧
    Real.sqrt (First.sq (M).w) = f.w*‖y‖

theorem parity (v w : First.V) (a : Fin 3 → ℂ) :
    Deformation.combine v w a + Deformation.combine v (-w) a = 2*Deformation.combine v 0 a := by
  unfold Deformation.combine
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.neg_apply,Pi.zero_apply,Complex.ofReal_neg,Complex.ofReal_zero]
  ring

include c h form s l hl g ht change target in
theorem corrected_directions (fix : m.HasCorrection c h t form s l hl y g ht (r:=r)) :
    Nonempty ((D).trials σ r ‖y‖ hl) := by
  obtain ⟨f,n,F,u⟩ := fix
  refine ⟨area ν,(M).metric ht,(M).v,(M).w,(M).size,
    fun _ v hv => ⟨m.mode c h t form s l hl y g ht change target v hv⟩,?_⟩
  intro small
  refine ⟨f,?_,u,?_⟩
  · intro x
    rw [F]
    exact (M).sample x
  · intro x
    apply (M).pair ht small
    have nz : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [mul_add,← f.energy.bel,n,mul_div_cancel₀ _ nz]
    exact parity _ _ _

include c h form s l hl g ht change target in
theorem reduced_drop (size : ‖y‖ ≤ 0.032845)
    (fix : m.visible t y < 2.98*‖y‖^2 → m.HasCorrection c h t form s l hl y g ht (r:=r)) :
    Tube.firstGap σ r - Tube.firstGap ν p ≤ -0.06367*‖y‖^2 := by
  rcases lt_or_ge (m.visible t y) (2.98*‖y‖^2) with small | big
  · have bounds := q.enclosure c
    rw [← q.first] at bounds ⊢
    obtain ⟨d⟩ := m.corrected_directions c h t form s l hl y g ht change target (fix small)
    exact Samples.drop d ht size bounds.1 bounds.2
  · have e := m.directional c h t form s l y g ht change target (by linarith only [size])
    linarith only [e,big,sq_nonneg ‖y‖]

#print axioms corrected_directions
#print axioms reduced_drop
end Quadratics
end
end Bolza.Quasi.Surface
