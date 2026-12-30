import EighteenBeltrami
import WPeriod
import WTransfer
import WPointAnalytic

/-! # Pointwise coordinates for every period direction -/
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
open scoped InnerProductSpace

private theorem radius_pos : 0 < diskRadius := by
  rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)

namespace Quadratics
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q)
    (form : ∀ y, Weight.AnalyticSection p m.phase (t.eval y))

def column (i : Fin 3) := (t.lift (m.harmonic i)).choose

omit [CompactSpace X] in
theorem column_rep (i : Fin 3) : (m.v i : X → ℂ) =ᵐ[area ν] t.eval (m.column t i) :=
  (t.lift (m.harmonic i)).choose_spec

include c h in
theorem column_orthonormal : Orthonormal ℂ (m.column t) :=
  Weight.lift_gram t.value t.hermitian m.v (m.orthonormal c h) t.frame
    (ae_of_all _ t.unit) (m.column t) (m.column_rep t)

def point (i : Fin 3) := t.eval (m.column t i)

omit [CompactSpace X] in
theorem point_rep (i : Fin 3) : m.point t i =ᵐ[area ν] m.corrected i :=
  (m.column_rep t i).symm.trans (m.rep i)

include form in
omit [CompactSpace X] in
theorem germs (i : Fin 3) (x : X) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      (fun z => ‖m.point t i (p x z)‖) =ᶠ[𝓝 0] (fun z => (1 - ‖z‖^2)^2 * ‖H z‖) := by
  obtain ⟨H,a,_,e⟩ := form (m.column t i) x
  refine ⟨H,a 0 (mem_closedBall_self radius_pos.le),?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) radius_pos] with z hz
  rw [point,e z hz,Weight.express,norm_mul,m.unit,one_mul,norm_smul,norm_star,
    Real.norm_of_nonneg (sq_nonneg _)]

def row (x : X) (i : Fin 3) := m.point t i x

include c h form in
theorem sample (x : X) :
    Nonempty (MassField.PointSample Cub.actual.q allowance.m (avg fun i => ‖m.row t x i‖^2)) := by
  have e := (m.weights c h).samples_of_analytic c (m.point t) (m.point_rep t) (m.germs t form) x
  simpa only [rms,avg,row,Fin.sum_univ_three] using e

include c h form in
theorem density (x : X) :
    0.064098 ≤ rms (m.row t x) ∧ rms (m.row t x) ≤ 0.095192 :=
  (m.weights c h).density_bounds c (m.point t) (m.point_rep t) (m.germs t form) x

/- Coordinates are simultaneous at all points of the surface. -/
include c h in
theorem coordinates (y : Q) :
    ∃ v w : First.V, ‖y‖^2 = First.sq v + First.sq w ∧
      ∀ x, t.eval y x = Deformation.combine v w (m.row t x) := by
  have ort := m.column_orthonormal c h t
  letI : FiniteDimensional ℂ Q := FiniteDimensional.of_finrank_pos (by rw [t.rank]; decide)
  have e : Submodule.span ℂ (Set.range (m.column t)) = ⊤ :=
    Submodule.eq_of_le_of_finrank_eq le_top (by
      rw [finrank_span_eq_card ort.linearIndependent,Fintype.card_fin,finrank_top,t.rank])
  have hy : y ∈ Submodule.span ℂ (Set.range (m.column t)) := by rw [e]; exact Submodule.mem_top
  obtain ⟨k,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hy
  refine ⟨fun i => (k i).im,fun i => (k i).re,?_,?_⟩
  · rw [Weight.power ort k,Fin.sum_univ_three,First.sq,First.sq]
    simp only [Complex.sq_norm,Complex.normSq_apply]
    ring
  · intro x
    rw [Weight.Periods.eval,map_sum,star_sum,Finset.mul_sum,Deformation.combine]
    apply Finset.sum_congr rfl
    intro i _
    have a : star (k i) = ((k i).re:ℂ) - ((k i).im:ℂ) * Complex.I := by
      apply Complex.ext <;> simp [Complex.star_def]
    rw [map_smul,smul_eq_mul,star_mul',a,row,point,Weight.Periods.eval]
    ring

include c h form in
theorem period_bound (y : Q) (x : X) : ‖t.value x y‖ ≤ 0.535 * ‖y‖ := by
  obtain ⟨v,w,e,k⟩ := m.coordinates c h t y
  have eq : ‖t.eval y x‖ = ‖t.value x y‖ := by
    rw [Weight.Periods.eval,norm_mul,t.unit,one_mul,norm_star]
  rw [← eq,k]
  apply Deformation.combined _ (norm_nonneg y) e
  simpa only [rms,avg,Fin.sum_univ_three] using (m.density c h t form x).2

#print axioms column_orthonormal
#print axioms coordinates
#print axioms sample
#print axioms period_bound
end Quadratics
end
end Bolza.Quasi.Surface
