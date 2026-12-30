import HChosen
import JClassical
import NineteenMeasure
import NineteenGapArea
import EighteenHeat

/-! # Heat trace from the pointwise diagonal identities

At time 7/20 the ordinary heat kernel has a continuous diagonal for
hyperbolic area. Its constant eigenfunction contributes 1/(4π) there.
Integrating the remaining nonnegative terms by monotone convergence
counts each normalized mode once. Changing from area to probability
measure then multiplies the diagonal and the contribution of every
nonidentity lift by 4π.
-/
namespace Bolza.Geo
open MeasureTheory Real Quasi Quasi.Surface Thermal.Geom Filter Topology
open scoped Bolza.Crossing
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 13000

/-- Two pointwise formulas for the area-normalized heat kernel on the diagonal.
The identity lift has the hyperbolic plane Plancherel value. -/
def HeatKernel (b : UniformDisk Quintic.base) (u : DiskBasis (area b.ν) b.cover) : Prop :=
  ∃ K : Quintic.base.Curve → ℝ, Continuous K ∧
    (∀ x, HasSum (fun i => heat (u.lam i) * u.φ i x ^ 2) (K x - (4*π)⁻¹)) ∧
    ∀ x, HasSum (fun z : {z : ℂ // z ∈ U ∧ z ≠ 0 ∧ b.cover x z = x} =>
      Thermal.kernel (d z.val)) (K x - Thermal.diagonal / (4*π))

namespace HeatKernel
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → ℂ → X}

private theorem square (u : DiskBasis μ p) (i : ℕ) :
    Integrable (fun x => u.φ i x ^ 2) μ ∧ (∫ x, u.φ i x ^ 2 ∂μ) = 1 := by
  refine ⟨(MemLp.ae_eq (u.version i) (Lp.memLp _)).integrable_sq,?_⟩
  simp only [sq]
  rw [← Integration.pairing (u.version i) (u.version i),
    orthonormal_iff_ite.mp u.basis.orthonormal,if_pos rfl]

private theorem spectral_sum (u : DiskBasis μ p) {F : X → ℝ} (hF : Integrable F μ)
    (hs : ∀ x, HasSum (fun i => heat (u.lam i) * u.φ i x ^ 2) (F x)) :
    HasSum (fun i => heat (u.lam i)) (∫ x, F x ∂μ) := by
  let f (i : ℕ) (x : X) := heat (u.lam i) * u.φ i x ^ 2
  have int (i : ℕ) : Integrable (f i) μ := (square u i).1.const_mul _
  have val (i : ℕ) : (∫ x, f i x ∂μ) = heat (u.lam i) := by
    unfold f
    rw [integral_const_mul,(square u i).2,mul_one]
  let s (n : ℕ) (x : X) := ∑ i ∈ Finset.range n, f i x
  have si (n : ℕ) : Integrable (s n) μ :=
    integrable_finset_sum _ (f:=f) fun i _ => int i
  have mono (x : X) : Monotone fun n => s n x := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [s,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (sq_nonneg _))
  have conv := integral_tendsto_of_tendsto_of_monotone si hF
    (Eventually.of_forall mono) (Eventually.of_forall fun x => (hs x).tendsto_sum_nat)
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => (exp_pos _).le) _).mpr
  refine conv.congr' (Eventually.of_forall fun n => ?_)
  unfold s
  rw [integral_finset_sum _ (f:=f) (fun i _ => int i)]
  exact Finset.sum_congr rfl fun i _ => val i

theorem trace {b : UniformDisk Quintic.base} {u : DiskBasis (area b.ν) b.cover}
    (k : HeatKernel b u) : Thermal.DiskTrace b.ν b.cover u.lam := by
  letI : IsProbabilityMeasure b.ν := b.prob
  obtain ⟨K,cont,spec,geom⟩ := k
  have int : Integrable K (area b.ν) :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have prob : Integrable K b.ν :=
    cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨fun x => 4*π * K x,prob.const_mul _,?_,?_⟩
  · have sm := spectral_sum u (int.sub (integrable_const (4*π)⁻¹)) spec
    simp only [Pi.sub_apply] at sm
    rw [integral_sub int (integrable_const _),integral_const,area_volume,smul_eq_mul,
      mul_inv_cancel₀ (by positivity : 4*π ≠ 0),Integration.scale (μ:=area b.ν) (ν:=b.ν) rfl] at sm
    rw [integral_const_mul]
    exact sm
  · intro x
    have h := (geom x).mul_left (4*π)
    rw [mul_sub,mul_div_cancel₀ _ (by positivity : 4*π ≠ 0)] at h
    exact h

#print axioms trace
end HeatKernel
end
end Bolza.Geo
