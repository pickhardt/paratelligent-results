import WCompression

/-! # The corrected scalar mass coefficient

The same density occurs twice, as an essentially bounded sample in the
moment calculation and as a continuous function in the mass comparison.
The period representatives identify them almost everywhere. -/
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

private theorem scalar_true {Y : Type} [MeasurableSpace Y] {μ : Measure Y}
    (d : Seed μ) (size : d.Size) (o : (d.data size).Orth) (v : Scalars μ)
    (φ : Fin 3 → Y → ℝ) (F : Y → ℝ)
    (hφ : ∀ i, ((v i).field : Y → ℝ) =ᵐ[μ] φ i)
    (hF : ∀ᵐ x ∂μ, F x = rms (fun i => (d.q i).field x)) :
    ((d.data size).fields o v).scalar true =
    ∫ x, (φ 0 x ^ 2 + φ 1 x ^ 2 + φ 2 x ^ 2) / 3 * F x ∂μ := by
  let D := (d.data size).density.field
  let t (i : Fin 3) (x : Y) := (D x).re * (v i).field x * (v i).field x
  have hi (i : Fin 3) : Integrable (t i) μ := mInt μ D (v i).field (v i).field
  trans ∫ x, (t 0 x + t 1 x + t 2 x) / 3 ∂μ
  · rw [integral_div,integral_add (f:=fun x => t 0 x + t 1 x) ((hi 0).add (hi 1)) (hi 2),
      integral_add (hi 0) (hi 1)]
    rfl
  · apply integral_congr_ae
    have z : ∀ᵐ x ∂μ, D x = (rms (fun i => (d.q i).field x) : ℂ) := average_ae d.q size true
    filter_upwards [ae_all_iff.mpr hφ,hF,z] with x p e f
    simp only [t,p,f,Complex.ofReal_re,e]
    ring

variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q)
    (t : Weight.Periods m.d Q) (s : SectorScalars q) (l : SixDisks q)
    {lam : ℝ} (hl : 0 ≤ lam)

theorem response (φ : Fin 3 → C(X,ℝ)) (F : C(X,ℝ))
    (ee : ∀ i x, φ i x = q.firstRep c b.iso i x)
    (ff : ∀ x, F x = avg (fun i => ‖m.row t x i‖^2)) :
    ((m.samples c h s l).coeff hl).W =
      lam * (MassField.areaInt (area ν) (MassField.sq φ * F) - 1/(4*Real.pi)) := by
  let w := m.weights c h
  have bnd := h.bounds b s w.raw w.base w.old
  have near := h.near c b w
  let d := (h.raw w.raw).seed (h.corrected c b w.field) bnd near Cub.actual.norms.2.2.1
  have dl : d.Law q.orbit.mirrors :=
    (h.raw w.raw).laws _ bnd near Cub.actual.norms.2.2.1 (h.raw_covariance b w.raw w.old)
      (h.true_covariance b c l.laws w.field w.updated)
  have size : d.Size := Moment.control (triangleAtlas ν q.res q.lengths q.orbit charts) d
    q.reaches dl (q.sector (h.reference s w.raw w.base)) Cub.actual.beltrami
    (allowance.bounds Cub.actual.norms.2.2.1).2.2.1
  have o := (d.data size).orth (d.covariant dl size)
  have hF : ∀ᵐ x ∂area ν, F x = rms (fun i => (d.q i).field x) := by
    filter_upwards [ae_all_iff.mpr (m.point_rep t)] with x f
    rw [ff,show m.row t x = fun i => m.corrected i x from funext f,rms,Fin.sum_univ_three]
    rfl
  have e := scalar_true d size o (q.scalar c b.iso) (q.firstRep c b.iso)
    F (q.firstRep_ae c b.iso) hF
  change lam * (((d.data size).fields o (q.scalar c b.iso)).scalar true - 1/(4*Real.pi)) = _
  rw [e]
  apply congrArg (fun k => lam * (k - 1/(4*Real.pi)))
  change (∫ x, _ ∂area ν) = ∫ x, (MassField.sq φ * F) x ∂area ν
  apply integral_congr_ae
  filter_upwards with x
  simp only [MassField.sq,ContinuousMap.smul_apply,ContinuousMap.add_apply,
    ContinuousMap.mul_apply,ContinuousMap.pow_apply,smul_eq_mul,ee]
  ring

#print axioms response
end Quadratics
end
end Bolza.Quasi.Surface
