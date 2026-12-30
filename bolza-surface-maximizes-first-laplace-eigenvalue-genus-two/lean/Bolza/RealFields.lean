import RealFieldsBase
import RealQuadraticCore

/-! The three products of monic one-forms span the quadratic differentials.
In a local unit frame their rotated coefficients are products of smooth
functions. Conjugation gives the local Beltrami field. This argument uses
pointwise identities on the entire curve, including the branch points.
-/
namespace Bolza.Geo.Quadratic
open PeriodSym.Curve MeasureTheory
open scoped ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 1600000

variable [MeasurableSpace Point] {μ : Measure Point} {ρ : Point → ℝ} {Q : Type}
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] (a : Quadratic μ ρ Q)
    {p : Probe}

theorem smooth_product (hp : p ∈ Probe.monic ρ) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z => p.rotation z ^ 2 * a.value (p.point z) (a.rr.product i j)) 0 := by
  have e : (fun z => p.rotation z ^ 2 * a.value (p.point z) (a.rr.product i j)) =
      (fun z => (p.rotation z * rawOmega ρ i (p.point z)) *
        (p.rotation z * rawOmega ρ j (p.point z))) := by
    funext z
    change p.rotation z ^ 2 * a.value (p.point z) (a.q (pairIndex i j)) = _
    rw [a.multiply]
    ring
  rw [e]
  exact (hp i).mul (hp j)

theorem smooth_value (hp : p ∈ Probe.monic ρ) (h : Q) :
    ContDiffAt ℝ ∞ (fun z => p.rotation z ^ 2 * a.value (p.point z) h) 0 := by
  let c := a.rr.pencil h
  have e : a.rr.synth c = h := a.rr.pencil.symm_apply_apply h
  rw [← e]
  change ContDiffAt ℝ ∞ (fun z => p.rotation z ^ 2 * a.value (p.point z)
    (c 0 • a.rr.product 0 0 + c 1 • a.rr.product 0 1 + c 2 • a.rr.product 1 1)) 0
  simp only [map_add,map_smul,smul_eq_mul,mul_add,mul_left_comm (p.rotation _ ^ 2)]
  exact ((contDiffAt_const.mul (a.smooth_product hp 0 0)).add
    (contDiffAt_const.mul (a.smooth_product hp 0 1))).add
    (contDiffAt_const.mul (a.smooth_product hp 1 1))

theorem smooth_bel (h : Q) : a.bel h ∈ (Probe.canonical ρ).tensor := by
  intro p hp
  change ContDiffAt ℝ ∞
    (fun z => conj (p.rotation z)^2 * conj (a.value (p.point z) h)) 0
  simpa only [map_mul,map_pow] using Probe.smooth_conj (a.smooth_value hp h)

#print axioms smooth_product
#print axioms smooth_value
#print axioms smooth_bel
end
end Bolza.Geo.Quadratic
