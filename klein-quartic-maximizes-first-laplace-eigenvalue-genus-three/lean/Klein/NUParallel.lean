import HFMass
import JMBase
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! In the flat coordinate s + i arctan(sinh r), a holomorphic
quadratic differential u+iv satisfies v_s = -cosh(r) u_r. Integrate
this single equation on rectangles to transport its zero mode. -/
namespace Klein.Stability
open MeasureTheory Real Finset Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 26000

structure Parallel (L : ℝ) where
  u : ℝ → ℝ → ℝ
  v : ℝ → ℝ → ℝ
  D : ℝ → ℝ → ℝ
  cu : Continuous (Function.uncurry u)
  cv : Continuous (Function.uncurry v)
  cd : Continuous (Function.uncurry D)
  periodic : ∀ r ∈ Icc (-0.98:ℝ) 0.98, v L r = v 0 r
  normal : ∀ s ∈ Icc (0:ℝ) L, ∀ r ∈ Icc (-0.98:ℝ) 0.98,
    HasDerivAt (u s) (D s r) r
  axial : ∀ s ∈ Icc (0:ℝ) L, ∀ r ∈ Icc (-0.98:ℝ) 0.98,
    HasDerivAt (fun t => v t r) (-cosh r * D s r) s

namespace Parallel
variable {L : ℝ} (p : Parallel L)

def mode (r : ℝ) := ∫ s in (0:ℝ)..L, p.u s r

theorem vanish (hl : 0 < L) (r : ℝ) (hr : r ∈ Icc (-0.98:ℝ) 0.98) :
    (∫ s in (0:ℝ)..L, p.D s r) = 0 := by
  have d : Continuous (fun s => -cosh r * p.D s r) :=
    continuous_const.mul (p.cd.comp (continuous_id.prodMk continuous_const))
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun s => p.v s r) (a:=(0:ℝ)) (b:=L) (fun s hs => p.axial s
      (by rwa [uIcc_of_le hl.le] at hs) r hr) (d.intervalIntegrable _ _)
  dsimp only at q
  rw [intervalIntegral.integral_const_mul,p.periodic _ hr,sub_self] at q
  exact (mul_eq_zero.mp q).resolve_left (neg_ne_zero.mpr (cosh_pos r).ne')

theorem swap (hl : 0 < L) (r : ℝ) (hr : -0.98 ≤ r) :
    (∫ s in (0:ℝ)..L, ∫ t in (-0.98:ℝ)..r, p.D s t) =
      ∫ t in (-0.98:ℝ)..r, ∫ s in (0:ℝ)..L, p.D s t := by
  simp_rw [intervalIntegral.integral_of_le hl.le,intervalIntegral.integral_of_le hr]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict]
  have q : IntegrableOn (Function.uncurry p.D) (Icc 0 L ×ˢ Icc (-0.98) r) (volume.prod volume) :=
    p.cd.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact q.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

theorem lower (hl : 0 < L) (r : ℝ) (h : r ∈ Icc (-0.98:ℝ) 0.98) :
    p.mode r = p.mode (-0.98) := by
  have v (u : ℝ) (hu : u ∈ Icc (-0.98) r) : u ∈ Icc (-0.98:ℝ) 0.98 := ⟨hu.1,hu.2.trans h.2⟩
  have inner (s : ℝ) (hs : s ∈ Icc 0 L) :
      (∫ t in (-0.98:ℝ)..r, p.D s t) = p.u s r - p.u s (-0.98) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le h.1]
      exact fun t ht => p.normal s hs t (v t ht)
    · exact (p.cd.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have first (u : ℝ) : Continuous (fun s => p.u s u) :=
    p.cu.comp (continuous_id.prodMk continuous_const)
  apply sub_eq_zero.mp
  rw [mode,mode,← intervalIntegral.integral_sub ((first r).intervalIntegrable _ _)
      ((first (-0.98)).intervalIntegrable _ _)]
  refine Eq.trans ?_ ((p.swap hl r h.1).trans ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl.le]
    exact fun s hs => (inner s hs).symm
  · rw [intervalIntegral.integral_congr (g:=fun _ => 0) (by
      rw [uIcc_of_le h.1]
      exact fun t ht => p.vanish hl t (v t ht))]
    simp

theorem constant (hl : 0 < L) (r : ℝ) (h : r ∈ Icc (-0.98:ℝ) 0.98) :
    p.mode r = p.mode 0 :=
  (p.lower hl r h).trans (p.lower hl 0 (by constructor <;> norm_num)).symm

#print axioms constant
end Parallel
end
end Klein.Stability
