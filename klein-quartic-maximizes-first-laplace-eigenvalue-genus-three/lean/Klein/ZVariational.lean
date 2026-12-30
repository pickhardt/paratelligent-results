import ZWeakBasis

/-! # Identifying the scalar variational objective

The admissible quotients are bounded below by zero. A single trial gives
an upper bound without any spectral input. A complete weak eigenbasis
attaining its positive gap identifies the infimum, with a normalized
first mode as minimizer. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 32000

variable {S U : Type} [MeasurableSpace S] [MeasurableSpace U]
    (a : Measure S) (ν : Measure U)
    (test : (S → ℝ) → Prop) (grad : (S → ℝ) → U → ℂ)

def firstValue : ℝ :=
  sInf {r : ℝ | ∃ f, test f ∧ (∫ x, f x ∂a) = 0 ∧ 0 < (∫ x, f x ^ 2 ∂a) ∧
    r = (∫ x, ‖grad f x‖ ^ 2 ∂ν) / (∫ x, f x ^ 2 ∂a)}

theorem firstValue_le {f : S → ℝ} (hf : test f) (mean : ∫ x, f x ∂a = 0)
    (pos : 0 < ∫ x, f x ^ 2 ∂a) :
    firstValue a ν test grad ≤ (∫ x, ‖grad f x‖ ^ 2 ∂ν) / (∫ x, f x ^ 2 ∂a) := by
  unfold firstValue
  refine csInf_le ?_ ⟨f,hf,mean,pos,rfl⟩
  refine ⟨0,?_⟩
  rintro r ⟨g,_,_,h,rfl⟩
  exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) h.le

namespace WeakBasis
variable {a ν test grad} {p : ℝ} (b : WeakBasis a ν test grad p)

theorem mode_mass (i : ℕ) : (∫ x, b.rep i x ^ 2 ∂a) = 1 := by
  have h : ⟪b.basis i,b.basis i⟫ = 1 := by
    rw [orthonormal_iff_ite.mp b.basis.orthonormal,if_pos rfl]
  rw [innerL2] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [b.reads i] with x hx
  rw [hx,sq]

theorem mode_mean (one : test (fun _ => 1)) (one_zero : ∀ x, grad (fun _ => 1) x = 0)
    (i : ℕ) (hi : i ≠ 0) : (∫ x, b.rep i x ∂a) = 0 := by
  have h := b.weak i _ one
  simp only [one_zero,inner_zero_right,integral_zero,mul_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (b.positive.trans_le (b.order i hi)).ne'

theorem mode_energy (i : ℕ) : (∫ x, ‖grad (b.rep i) x‖ ^ 2 ∂ν) = b.levels i := by
  have h := b.weak i _ (b.smooth i)
  simp only [real_inner_self_eq_norm_sq,← sq,b.mode_mass i,mul_one] at h
  exact h

theorem value (one : test (fun _ => 1)) (one_zero : ∀ x, grad (fun _ => 1) x = 0)
    (attain : b.levels 1 = p) : firstValue a ν test grad = p := by
  have mean := b.mode_mean one one_zero 1 one_ne_zero
  have pos : 0 < ∫ x, b.rep 1 x ^ 2 ∂a := by rw [b.mode_mass]; exact zero_lt_one
  refine le_antisymm ?_ ?_
  · have h := firstValue_le a ν test grad (b.smooth 1) mean pos
    rwa [b.mode_energy,b.mode_mass,div_one,attain] at h
  · unfold firstValue
    refine le_csInf ⟨_,b.rep 1,b.smooth 1,mean,pos,rfl⟩ ?_
    rintro r ⟨f,hf,h,hp,rfl⟩
    exact (le_div_iff₀ hp).mpr (b.poincare one one_zero hf h hp)

#print axioms firstValue_le
#print axioms value
end WeakBasis
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
