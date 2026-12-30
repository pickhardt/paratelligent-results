import JAdj
import JLocal
import JProduct
import ILadderMoment

/-! # The scalar eigenvalue equation in weak form

A twice differentiable eigenfunction can be paired against smooth
sections. Two applications of adjointness suffice, so there is no need
to take higher derivatives of a spectral mode. -/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


open Moment Quasi.Surface

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    {c : Tube.Centered p} {u : X → ℝ} {t : ℝ}

theorem scalar_reg (a : ℝ) (h : C2 p u) :
    Reg c 2 0 (fun x => ((a * u x : ℝ) : ℂ)) := by
  intro x
  rw [zero]
  exact GreenDisk.smooth_lift (contDiffAt_const.mul (GreenDisk.disk_two h x))

variable [MeasurableSpace X] [T2Space X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]

theorem weak_scalar (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => p x z))
    (charts : ∀ x, Disk.Chart μ (p x)) (a : ℝ) (h : C2 p u)
    (eig : ∀ x, lap p u x = t * u x) :
    MemLp (fun x => ((a * u x : ℝ) : ℂ)) 2 μ ∧
    ∀ f, Reg c ∞ 0 f →
      dot μ (L c 1 (R c 0 f)) (fun x => ((a * u x : ℝ) : ℂ)) =
      (t:ℂ) * dot μ f (fun x => ((a * u x : ℝ) : ℂ)) := by
  let g (x : X) := ((a * u x : ℝ) : ℂ)
  have g₂ : Reg c 2 0 g := scalar_reg a h
  have g₁ : Reg c 1 0 g := fun x => (g₂ x).of_le (by norm_num)
  refine ⟨(bounded μ meas g₁).mono_exponent le_top,fun f hf => ?_⟩
  have e : L c 1 (R c 0 g) = t • g := by
    unfold g
    rw [laplacian a h]
    funext x
    rw [Pi.smul_apply,Complex.real_smul,eig]
    push_cast
    ring
  have df : Reg c 1 1 (R c 0 f) := Reg.up (k:=1) hf.c2
  have dg : Reg c 1 1 (R c 0 g) := Reg.up (k:=1) g₂
  change dot μ (L c 1 (R c 0 f)) g = _
  rw [dot_flip,← adj meas charts g₁ df,← dot_flip,adj meas charts hf.c1 dg,e,dot_scale]

#print axioms weak_scalar
end
end Bolza.Crossing.DiskOps

