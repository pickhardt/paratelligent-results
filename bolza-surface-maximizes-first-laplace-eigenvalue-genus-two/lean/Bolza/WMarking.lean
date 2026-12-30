import WPull

/-! # The marking attached to a period deformation

The curvature equation on the fixed smooth surface supplies the
comparison of the two measures. Direction coordinates and the pointwise
radial sample come from the projected basis. -/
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
structure ConformalChange (μ σ : Measure X) (bel : X → ℂ) where
  u : X → ℝ
  op : X → ℝ
  continuous : Continuous u
  curvature : ∀ x, op x + jac (bel x) (u x) = 1
  minimum : ∀ x, (∀ y, u x ≤ u y) → op x ≤ 0
  maximum : ∀ x, (∀ y, u y ≤ u x) → 0 ≤ op x
  change : μ.withDensity (fun x => ENNReal.ofReal (jac (bel x) (u x))) =
      ENNReal.ofReal (4*Real.pi) • σ

namespace Quadratics
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q)
    (form : ∀ y, Weight.AnalyticSection p m.phase (t.eval y))
    (s : SectorScalars q) (l : SixDisks q)

def samples : Samples := (m.companions c h s l).samples

include form c in
omit [CompactSpace X] in
theorem norm_continuous (y : Q) : Continuous (fun x => ‖t.eval y x‖) := by
  have pos : 0 < diskRadius := by
    rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  apply c.norm_from_analytic
  intro x
  obtain ⟨H,a,_,e⟩ := form y x
  refine ⟨H,a 0 (mem_closedBall_self pos.le),?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) pos] with z hz
  rw [e z hz,Weight.express,norm_mul,m.unit,one_mul,norm_smul,norm_star,
    Real.norm_of_nonneg (sq_nonneg _)]

variable {σ : Measure X} {lam : ℝ} (hl : 0 ≤ lam)
  (y : Q) (g : ConformalChange (area ν) σ (t.eval y))

def marking : Marking (area ν) σ ‖y‖ ((m.samples c h s l).coeff hl) := by
  let v := (m.coordinates c h t y).choose
  let w := (m.coordinates c h t y).choose_spec.choose
  have eq : ‖y‖^2 = First.sq v + First.sq w ∧
      ∀ x, t.eval y x = Deformation.combine v w (m.row t x) :=
    (m.coordinates c h t y).choose_spec.choose_spec
  refine ⟨v,w,eq.1,m.row t,m.sample c h t form,area_volume ν,g.u,g.op,?_,?_,?_,?_,?_⟩
  · intro x
    rw [← eq.2]
    exact g.curvature x
  · obtain ⟨x,_,a⟩ := isCompact_univ.exists_isMinOn ⟨q.orbit.center,Set.mem_univ _⟩
      g.continuous.continuousOn
    have e : ∀ y, g.u x ≤ g.u y := fun y => a (Set.mem_univ y)
    exact ⟨x,e,g.minimum x e⟩
  · obtain ⟨x,_,a⟩ := isCompact_univ.exists_isMaxOn ⟨q.orbit.center,Set.mem_univ _⟩
      g.continuous.continuousOn
    have e : ∀ y, g.u y ≤ g.u x := fun y => a (Set.mem_univ y)
    exact ⟨x,e,g.maximum x e⟩
  · simp_rw [← eq.2]
    unfold jac
    have hc := m.norm_continuous c t form y
    have hu := g.continuous
    exact Continuous.measurable (by fun_prop)
  · simp_rw [← eq.2]
    exact g.change

#print axioms marking
end Quadratics
end
end Bolza.Quasi.Surface
