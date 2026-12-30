import JAdjBound
import JAdjFlux
import JChart

/-! # Adjointness of the two disk operators

The two products are integrable separately by regularity and compactness.
Testing the contracted form with 1 and i yields equality of the full
Hermitian integrals, linear in the first entry.
-/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem int_prod {f g : X → ℂ} (hf : MemLp f ⊤ μ) (hg : MemLp g ⊤ μ) :
    Integrable (fun x => f x * star (g x)) μ := by
  have u : MemLp (fun x => star (g x)) ⊤ μ := by
    refine hg.norm.mono' (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_star]
  exact (show MemLp (fun x => f x * star (g x)) ⊤ μ from u.mul' hf).integrable le_top

variable [TopologicalSpace X] [T2Space X] [BorelSpace X] [CompactSpace X]
    {p : X → ℂ → X} {c : Tube.Centered p} {f g : X → ℂ} {n : ℕ}

theorem adj (meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => p x z))
    (charts : ∀ x, Disk.Chart μ (p x)) (hf : Reg c 1 n f) (hg : Reg c 1 (n+1) g) :
    Moment.dot μ (R c n f) g = Moment.dot μ f (L c (n+1) g) := by
  have fr : Reg c 0 (n+1) (R c n f) := Reg.up (k:=0) (by simpa using hf)
  have gl : Reg c 0 n (L c (n+1) g) := Reg.low (k:=0) (by simpa using hg)
  have u := int_prod (bounded0 μ meas fr) (bounded μ meas hg)
  have v := int_prod (bounded μ meas hf) (bounded0 μ meas gl)
  let d x := R c n f x * star (g x) - f x * star (L c (n+1) g x)
  have hd : Integrable d μ := u.sub v
  have r : (∫ x, (d x).re ∂μ) = 0 := by
    simpa only [one_mul,conj_re,d] using stokes_pair (stokes_of_charts c charts) hf hg 1
  have i : (∫ x, (d x).im ∂μ) = 0 := by
    simpa only [mul_re,I_re,I_im,conj_im,zero_mul,one_mul,zero_sub,neg_neg,d] using
      stokes_pair (stokes_of_charts c charts) hf hg I
  apply sub_eq_zero.mp
  unfold Moment.dot
  rw [← integral_sub u v]
  change (∫ x, d x ∂μ) = 0
  exact Complex.ext ((integral_re hd).symm.trans r) ((integral_im hd).symm.trans i)

#print axioms adj
end
end Bolza.Crossing.DiskOps
