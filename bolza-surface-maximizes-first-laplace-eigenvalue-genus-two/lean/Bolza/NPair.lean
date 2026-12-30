import NAdj
import NFinite
import RealEnergy

/-! # Scalar Stokes and orthogonality in the algebraic coframe

The disk derivative has a factor two from the hyperbolic scale. Both
entries of a Hermitian pair acquire the same unit complex phase. The
phases cancel before integration. Thus the centered adjoint identities
give Stokes and orthogonality for the measured algebraic derivatives.
-/
namespace Bolza.Geo.HyperbolicData
open MeasureTheory PeriodSym.Curve GeoProducts Metric Filter Topology Quasi.Surface
open Crossing Crossing.DiskOps
open scoped InnerProductSpace ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 25000

variable {ρ : Point → ℝ} (m : HyperbolicData ρ)
    {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {p : X → ℂ → X} (c : Tube.Centered p)
    (j : X → Point)
    (cov : ∀ x z, z ∈ ball (0:ℂ) diskRadius → j (p x z) = m.disks.cover (j x) z)
    {μ : Measure X}
    (mp : MeasurePreserving j μ (SheetArea.measure ρ))
    (mem : ∀ w : functions, MemLp (derivative ρ w) 2 (SheetArea.measure ρ))

include mp in
omit [TopologicalSpace X] in
private theorem sheet_inner (f g : Forms ρ) :
    (∫ x, star (f (j x)) * g (j x) ∂μ) = ⟪f,g⟫_ℂ := by
  have h : AEStronglyMeasurable (fun y => ⟪f y,g y⟫_ℂ) (Measure.map j μ) := by
    rw [mp.map_eq]
    exact (L2.integrable_inner (𝕜 := ℂ) f g).aestronglyMeasurable
  have k := integral_map mp.measurable.aemeasurable h
  rw [mp.map_eq] at k
  rw [L2.inner_def,k]
  exact integral_congr_ae (Eventually.of_forall fun x => (RCLike.inner_apply' _ _).symm)

include cov mp in
theorem raised_ae (w : functions) :
    ∀ᵐ x ∂μ, R c 0 (w ∘ j) x = 2 * m.phase (j x) 0 * del ρ mem w (j x) := by
  letI := SheetArea.nonatomic ρ
  filter_upwards [mp.quasiMeasurePreserving.ae (del_apply ρ mem w),
    mp.quasiMeasurePreserving.ae (regular_full (SheetArea.measure ρ) (Equiv.refl Point))]
    with x h hx
  rw [h,m.scalar_raise c j cov w x hx]

omit [TopologicalSpace X] in
private theorem phase_pair (x : Point) (u v : ℂ) :
    2 * m.phase x 0 * u * star (m.phase x 0 * v) = 2 * (star v * u) := by
  have e : star (m.phase x 0) * m.phase x 0 = 1 := by
    rw [Complex.star_def,Complex.conj_mul',m.unit _ (mem_ball_self one_pos)]
    norm_num
  rw [star_mul']
  linear_combination 2 * u * star v * e

include cov mp in
theorem derivative_pair (w : functions) (f : Forms ρ) :
    Moment.dot μ (R c 0 (w ∘ j)) (fun x => m.phase (j x) 0 * f (j x)) =
      2 * ⟪f,del ρ mem w⟫_ℂ := by
  rw [Moment.dot,← sheet_inner j mp,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [m.raised_ae c j cov mp mem w] with x hx
  rw [hx]
  exact m.phase_pair _ _ _

include cov mp in
private theorem pair_two (w v : functions) :
    Moment.dot μ (R c 0 (w ∘ j)) (R c 0 (Complex.conjCLE ∘ (v ∘ j))) =
      2 * (2 * ⟪del ρ mem (functions.conjugation v),del ρ mem w⟫_ℂ) := by
  rw [← m.derivative_pair c j cov mp mem,Moment.dot,Moment.dot,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [m.raised_ae c j cov mp mem (functions.conjugation v)] with x hx
  change _ * star (R c 0 (functions.conjugation v ∘ j) x) = _
  rw [hx,star_mul',star_mul',show star (2:ℂ) = 2 by norm_num,star_mul']
  ring

variable [T2Space X] [BorelSpace X] [CompactSpace X]
    {ν : Measure X} [IsFiniteMeasure ν]
    (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (charts : ∀ x, Disk.Chart ν (p x))
    (pres : MeasurePreserving j (Quasi.Surface.area ν) (SheetArea.measure ρ))

include c cov meas charts pres in
theorem derivative_stokes (mem : ∀ w : functions, MemLp (derivative ρ w) 2 (SheetArea.measure ρ))
    (w v : functions) :
    ⟪del ρ mem (functions.conjugation v),del ρ mem w⟫_ℂ =
      ⟪del ρ mem (functions.conjugation w),del ρ mem v⟫_ℂ := by
  have e := scalar_symmetry meas charts (m.scalar_reg c j cov w).c2 (m.scalar_reg c j cov v).c2
  rw [m.pair_two c j cov pres mem,m.pair_two c j cov pres mem] at e
  exact mul_left_cancel₀ two_ne_zero (mul_left_cancel₀ two_ne_zero e)

include c cov meas charts pres in
theorem derivative_orthogonal (mem : ∀ w : functions, MemLp (derivative ρ w) 2 (SheetArea.measure ρ))
    (d : Density ρ) (i : Fin 2) (w : functions) :
    ⟪d.mode i,del ρ mem w⟫_ℂ = 0 := by
  apply (mul_eq_zero.mp (show 2 * ⟪d.mode i,del ρ mem w⟫_ℂ = 0 from ?_)).resolve_left two_ne_zero
  rw [← m.derivative_pair c j cov pres mem]
  refine Eq.trans ?_ (monic_zero meas charts (m.scalar_reg c j cov w).c1
    (m.scalar_form_reg c j cov i).c1 (m.scalar_form_low c j cov i))
  apply integral_congr_ae
  filter_upwards [pres.quasiMeasurePreserving.ae (d.mode_ae i)] with x hx
  rw [hx]

include c cov meas charts pres in
theorem derivative_wedge (mem : ∀ w : functions, MemLp (derivative ρ w) 2 (SheetArea.measure ρ))
    (d : Density ρ) (w v : functions) (y : Forms ρ) (hy : y ∈ d.space) :
    wedge (del ρ mem v,del ρ mem (functions.conjugation v) + y)
      (del ρ mem w,del ρ mem (functions.conjugation w)) = 0 := by
  have h := d.orthogonal (del ρ mem)
    (m.derivative_orthogonal c j cov meas charts pres mem d) y hy w
  simpa only [wedge,inner_add_left,h,add_zero,sub_eq_zero] using
    m.derivative_stokes c j cov meas charts pres mem v w

#print axioms derivative_pair
#print axioms derivative_stokes
#print axioms derivative_orthogonal
#print axioms derivative_wedge
end
end Bolza.Geo.HyperbolicData
