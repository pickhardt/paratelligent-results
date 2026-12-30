import NPeriodPlane
import PPeSpan

/-! # Classification of numerator functions on every quintic

If a first-kind form has zero period vector, the first-kind pairing
makes its mass zero. Continuity on the ordinary locus then forces the
numerator to vanish there, independently of the values assigned at the
roots of the quintic. Subtract the linear form with the same periods to
recover the general case.
-/
namespace Bolza.Geo
open MeasureTheory Filter Topology PeriodHodge
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

namespace Paths.Pairing
variable {q : Quintic} {b : Paths q} (h : b.Pairing)
include h

theorem zero_regular {f : ℂ → ℂ} (hf : q.FirstKind f) (hz : b.period f = 0)
    (x : ℂ) (hx : q.f x ≠ 0) : f x = 0 := by
  have rel := h f f hf hf
  have e := rel.square.symm
  rw [hz,map_zero,LinearMap.zero_apply] at e
  have zero : (∫ z : ℂ, SheetPair.mass q.f f z) = 0 :=
    Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (by norm_num) Complex.I_ne_zero))
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun z => div_nonneg (sq_nonneg _) (norm_nonneg _))
    (SheetPair.mass_integrable _ _ (rel true).1)).mp zero
  have root := SheetPair.root_sq q.f x
  have nz : SheetPair.root q.f x ≠ 0 := by
    intro r
    exact hx (by rw [← root,r]; norm_num)
  by_contra ne
  have good := (hf.analytic_off root nz).continuousAt.eventually_ne ne
  have away := (q.analytic_f x).continuousAt.eventually_ne hx
  have freq := mem_closure_iff_frequently.mp (Measure.dense_of_ae ae x)
  obtain ⟨z,ez,fz,qz⟩ := (freq.and_eventually (good.and away)).exists
  exact div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr fz)) (norm_ne_zero_iff.mpr qz) ez

theorem span_regular (f : ℂ → ℂ) (hf : q.FirstKind f) :
    ∃ c d : ℂ, (∀ z : ℂ, q.f z ≠ 0 → f z = c + d*z) ∧
      b.period f = b.period (fun x => c+d*x) := by
  have mem := b.mem hf
  rw [← h.columns_eq] at mem
  obtain ⟨a,ha⟩ := mem
  let g := fun x : ℂ => a 0 + a 1 * x
  have hg : q.FirstKind g := q.linear_first _ _
  have eq : b.period g = b.period f := ha
  refine ⟨a 0,a 1,?_,eq.symm⟩
  have diff := hf.add (hg.smul (-1))
  have hz : b.period (f + (-1:ℂ) • g) = 0 := by
    rw [b.period_add hf (hg.smul _),b.period_smul,eq]
    simp
  intro z hq
  have hv := h.zero_regular diff hz z hq
  change f z = g z
  apply sub_eq_zero.mp
  simpa [sub_eq_add_neg] using hv

#print axioms zero_regular
#print axioms span_regular
end Paths.Pairing
end
end Bolza.Geo
