import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-! # From a volume shear to boundary flux

On a cylinder around a component of the fixed locus, contract the
stress with the axial Killing vector. In Fermi coordinates the area
density is absorbed into each of the two current components. A closed
current has constant normal period. Consequently any smooth twist
profile with the prescribed endpoint values measures the same flux.
-/
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

namespace Gallery
open MeasureTheory Set

private theorem swap {L R : ℝ} (hl : 0 ≤ L) (hr : 0 ≤ R) (f : ℝ → ℝ → ℂ)
    (c : Continuous (Function.uncurry f)) :
    (∫ s in (0:ℝ)..L, ∫ t in (0:ℝ)..R, f s t) =
      ∫ t in (0:ℝ)..R, ∫ s in (0:ℝ)..L, f s t := by
  simp_rw [intervalIntegral.integral_of_le hl,intervalIntegral.integral_of_le hr]
  apply MeasureTheory.integral_integral_swap
  rw [Measure.prod_restrict]
  have q : IntegrableOn (Function.uncurry f) (Icc 0 L ×ˢ Icc 0 R) (volume.prod volume) :=
    c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact q.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

structure Current where
  L : ℝ
  R : ℝ
  length : 0 < L
  width : 0 < R
  P : ℝ → ℝ → ℂ
  Q : ℝ → ℝ → ℂ
  D : ℝ → ℝ → ℂ
  continuous : Continuous (Function.uncurry D)
  periodic : ∀ r ∈ Icc 0 R, Q L r = Q 0 r
  normal : ∀ s ∈ Icc 0 L, ∀ r ∈ Icc 0 R, HasDerivAt (P s) (D s r) r
  axial : ∀ s ∈ Icc 0 L, ∀ r ∈ Icc 0 R, HasDerivAt (fun t => Q t r) (-D s r) s
  cutoff : ℝ → ℂ
  rate : ℝ → ℂ
  left : cutoff 0 = 1
  right : cutoff R = 0
  diff : ∀ r ∈ Icc 0 R, HasDerivAt cutoff (rate r) r
  smooth : Continuous rate

namespace Current
variable (a : Current)

def period (r : ℝ) := ∫ s in (0:ℝ)..a.L, a.P s r
def shear := -(∫ r in (0:ℝ)..a.R, a.rate r * a.period r)

theorem const (r : ℝ) (h : r ∈ Icc 0 a.R)
    (i : Continuous (Function.uncurry a.P)) : a.period r = a.period 0 := by
  have v (u : ℝ) (hu : u ∈ Icc 0 r) : u ∈ Icc 0 a.R := ⟨hu.1,hu.2.trans h.2⟩
  have inner (s : ℝ) (hs : s ∈ Icc 0 a.L) :
      (∫ t in (0:ℝ)..r, a.D s t) = a.P s r - a.P s 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le h.1]
      exact fun t ht => a.normal s hs t (v t ht)
    · exact (a.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have outer (t : ℝ) (ht : t ∈ Icc 0 r) :
      (∫ s in (0:ℝ)..a.L, a.D s t) = 0 := by
    have d : Continuous (fun s => -a.D s t) :=
      (a.continuous.comp (continuous_id.prodMk continuous_const)).neg
    have l := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun s => a.Q s t) (a:=(0:ℝ)) (b:=a.L) (fun s hs => a.axial s
        (by rwa [uIcc_of_le a.length.le] at hs) t (v t ht)) (d.intervalIntegrable _ _)
    dsimp only at l
    rw [intervalIntegral.integral_neg,a.periodic _ (v t ht),sub_self,neg_eq_zero] at l
    exact l
  have last := swap a.length.le h.1 a.D a.continuous
  have first (u : ℝ) : Continuous (fun s => a.P s u) :=
    i.comp (continuous_id.prodMk continuous_const)
  apply sub_eq_zero.mp
  rw [period,period,← intervalIntegral.integral_sub ((first r).intervalIntegrable _ _)
      ((first 0).intervalIntegrable _ _)]
  refine Eq.trans ?_ (last.trans ?_)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le a.length.le]
    exact fun s hs => (inner s hs).symm
  · rw [intervalIntegral.integral_congr (g:=fun _ => 0) (by rw [uIcc_of_le h.1];exact outer)]
    simp

theorem boundary (c : Continuous (Function.uncurry a.P)) : a.shear = a.period 0 := by
  have x : (∫ r in (0:ℝ)..a.R, a.rate r) = -1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=a.cutoff)
        (by rw [uIcc_of_le a.width.le]; exact a.diff) (a.smooth.intervalIntegrable _ _),
      a.right,a.left,zero_sub]
  have q : (∫ r in (0:ℝ)..a.R, a.rate r * a.period r) =
      ∫ r in (0:ℝ)..a.R, a.rate r * a.period 0 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le a.width.le]
    exact fun r h => congrArg (a.rate r * ·) (a.const r h c)
  rw [shear,q,intervalIntegral.integral_mul_const,x,neg_one_mul,neg_neg]

#print axioms boundary
end Current
end Gallery
end
end Klein.Stability
