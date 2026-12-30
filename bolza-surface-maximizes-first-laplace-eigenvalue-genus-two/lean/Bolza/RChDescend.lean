import RChLift

/-! # Descent of a single-valued primitive

A smooth disk function constant on the fibers of its covering projection
defines a smooth scalar on the curve. At each ordinary point, lift the
local x chart. The derivative of the lifted chart cancels the derivative
of the covering abscissa, giving the prescribed one-form.
-/
namespace Bolza.Geo.UniformDisk
open Quintic PeriodSym.Curve GeoProducts Filter Topology Metric
open scoped ContDiff
open private Bolza.Geo.UniformDisk.disk_germ Bolza.Geo.UniformDisk.affine_agree from RChart
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 21000

variable (b : UniformDisk Quintic.base)
  (o : Crossing.OrdinaryProjection Quintic.base b.cover) (x : Quintic.base.Curve)
include o

theorem analytic_at_ordinary {t : ℂ} (ht : t ∈ ball (0:ℂ) 1)
    (n : P (abscissa (basePoint (b.cover x t))) ≠ 0) :
    AnalyticAt ℂ (fun u => abscissa (basePoint (b.cover x u))) t := by
  obtain ⟨g,rfl,eq⟩ := b.disk_germ o x ht
  obtain ⟨ha,ea⟩ := (Bolza.Geo.UniformDisk.affine_agree g).self_of_nhds (by rw [eq.self_of_nhds]; exact n)
  exact ha.congr (ea.trans (eq.mono fun _ hu => congrArg abscissa hu))

theorem descend_function (G : ℂ → ℂ) (smooth : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ G z)
    (fiber : ∀ z ∈ ball (0:ℂ) 1, ∀ w ∈ ball (0:ℂ) 1, b.cover x z = b.cover x w → G z = G w) :
    ∃ w : functions, ∀ z ∈ ball (0:ℂ) 1, w (basePoint (b.cover x z)) = G z := by
  choose r hr e using b.onto_disk x
  let w : Point → ℂ := fun u => G (r (basePoint.symm u))
  have read (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : w (basePoint (b.cover x z)) = G z := by
    dsimp only [w]
    rw [Equiv.symm_apply_apply]
    exact fiber _ (hr _) _ hz (e _)
  refine ⟨⟨w,?_⟩,read⟩
  intro a
  obtain ⟨Z,hZ,mem,k⟩ := b.germ_lift o x a
  apply ((smooth _ mem).comp a.t (hZ.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
  filter_upwards [k,hZ.continuousAt.eventually (isOpen_ball.mem_nhds mem)] with z ez hz
  rw [← ez]
  exact read _ hz

theorem descend (α : TangentForm) (G : ℂ → ℂ)
    (smooth : ∀ z ∈ ball (0:ℂ) 1, ContDiffAt ℝ ∞ G z)
    (d : ∀ z ∈ ball (0:ℂ) 1, P (abscissa (basePoint (b.cover x z))) ≠ 0 → ∀ v : ℂ,
      fderiv ℝ G z v = α (basePoint (b.cover x z))
        (deriv (fun u => abscissa (basePoint (b.cover x u))) z * v))
    (fiber : ∀ z ∈ ball (0:ℂ) 1, ∀ w ∈ ball (0:ℂ) 1, b.cover x z = b.cover x w → G z = G w) :
    ∃ w : functions, ∀ p, P (abscissa p) ≠ 0 → ∀ v, α p v = LocalX.D p w v := by
  obtain ⟨w,read⟩ := b.descend_function o x G smooth fiber
  refine ⟨w,fun p hp v => ?_⟩
  let a : CurveGerm := ⟨false,abscissa p,id,LocalX.root p,analyticAt_id,
    LocalX.analytic p hp,Eventually.of_forall (LocalX.equation p hp)⟩
  obtain ⟨Z,hZ,mem,k⟩ := b.germ_lift o x a
  change AnalyticAt ℂ Z (abscissa p) at hZ
  change Z (abscissa p) ∈ ball (0:ℂ) 1 at mem
  change ∀ᶠ z in 𝓝 (abscissa p), basePoint (b.cover x (Z z)) = LocalX.chart p z at k
  have pt := k.self_of_nhds.trans (LocalX.center p hp)
  have n : P (abscissa (basePoint (b.cover x (Z (abscissa p))))) ≠ 0 := by rwa [pt]
  let X (z : ℂ) := abscissa (basePoint (b.cover x z))
  have left : X ∘ Z =ᶠ[𝓝 (abscissa p)] id := by
    filter_upwards [k] with z hz
    change abscissa (basePoint (b.cover x (Z z))) = z
    rw [hz,LocalX.chart,basePoint_aff _ (LocalX.equation _ hp _)]
    rfl
  have chain : deriv X (Z (abscissa p)) * deriv Z (abscissa p) = 1 := by
    have dx := b.analytic_at_ordinary o x mem n
    have h := dx.differentiableAt.hasDerivAt.comp (abscissa p) hZ.differentiableAt.hasDerivAt
    exact h.deriv.symm.trans (left.deriv_eq.trans (deriv_id _))
  have val : (fun z => w (LocalX.chart p z)) =ᶠ[𝓝 (abscissa p)] G ∘ Z := by
    filter_upwards [k,hZ.continuousAt.eventually (isOpen_ball.mem_nhds mem)] with z ez hz
    rw [← ez]
    exact read _ hz
  have dw := (((smooth _ mem).differentiableAt (by simp)).hasFDerivAt.comp (abscissa p)
    (hZ.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq val
  rw [LocalX.D,dw.fderiv]
  change α p v = fderiv ℝ G (Z (abscissa p)) (v * deriv Z (abscissa p))
  rw [d _ mem n,pt]
  change α p v = α p (deriv X (Z (abscissa p)) * (v * deriv Z (abscissa p)))
  rw [mul_comm v,← mul_assoc,chain,one_mul]

#print axioms analytic_at_ordinary
#print axioms descend_function
#print axioms descend
end
end Bolza.Geo.UniformDisk
