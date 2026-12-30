import HLDisk
import HFModes
import HFCharacter

/-! # Invariant and individual arclength estimates

For the invariant estimate, sum over the translates of a single
differential, permute the old cores and interchange only finite sums
and integrals. For one core alone use the periodic expansion on its
own collar. The collars for different cores need not be disjoint.
-/
namespace Klein.Core
open Finset MeasureTheory Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

structure CoreData (t L : ℝ) (X Y : ℕ → ℝ → ℝ) where
  pos : 0 < L
  rotation : Rotation.Action t
  basis : Fin 21 → ℝ → SixVector
  regular : ∀ i j, ContinuousOn (fun s => basis i s j) (Set.Icc 0 L)
  localChart : ∀ i, ∀ s ∈ Set.Icc 0 L, ∀ x,
    Stability.Centered (evaluate (basis i s) x) (√(sqSize x))
  perm : Fin 168 → Equiv.Perm (Fin 21)
  parameter : Fin 168 → Fin 21 → ℝ ≃ᵐ ℝ
  isometry : ∀ g i, MeasurePreserving (parameter g i) (arc L) (arc L)
  along : ∀ g i, ∀ᵐ s ∂arc L,
    ‖evaluate (basis i s) (rotation.orbit.col g)‖^2 =
      X (perm g i) (parameter g i s)^2 + Y (perm g i) (parameter g i s)^2
  collars : ∀ i ∈ range 21, Modes t L (X i) (Y i)

namespace CoreData
variable {t L : ℝ} {X Y : ℕ → ℝ → ℝ} (d : CoreData t L X Y)

theorem disk (i : Fin 21) (s : ℝ) (hs : s ∈ Set.Icc 0 L) (x : SixVector) :
    ‖evaluate (d.basis i s) x‖^2 ≤ 0.51^2 * sqSize x := by
  have q := pow_le_pow_left₀ (norm_nonneg _) ((d.localChart i s hs x).bound (sqrt_nonneg _)) 2
  rw [mul_pow,sq_sqrt (by unfold sqSize; positivity : 0 ≤ sqSize x)] at q
  exact q

def entry (i : Fin 21) (g : Fin 168) (s : ℝ) :=
  ‖evaluate (d.basis i s) (d.rotation.orbit.col g)‖^2

/-- A rotation or reflection of the half-open period can be extended
by the identity off that period. Thus the transport law only needs
the pointwise equality of the norms almost everywhere. -/
theorem transport (g : Fin 168) (i : Fin 21) :
    (∫ s, d.entry i g s ∂arc L) = energy L (X (d.perm g i)) (Y (d.perm g i)) := by
  exact (integral_congr_ae (d.along g i)).trans ((d.isometry g i).integral_comp'
    (fun s => X (d.perm g i) s ^ 2 + Y (d.perm g i) s ^ 2))

theorem integrable (i : Fin 21) (g : Fin 168) : Integrable (d.entry i g) (arc L) := by
  have h : ContinuousOn (fun s => evaluate (d.basis i s) (d.rotation.orbit.col g)) (Set.Icc 0 L) := by
    unfold evaluate
    exact continuousOn_finset_sum _ fun j _ => (d.regular i j).mul continuousOn_const
  exact (h.norm.pow 2).integrableOn_compact isCompact_Icc

theorem average (i : Fin 21) :
    ∑ g, (∫ s, d.entry i g s ∂arc L) ≤ 28*t^2*0.51^2 * L := by
  have h (g : Fin 168) (_ : g ∈ (univ : Finset (Fin 168))) := d.integrable i g
  rw [← integral_finset_sum univ h]
  have a := (arc_int L).const_mul (28*t^2*0.51^2)
  have e : ∀ᵐ s ∂arc L, (∑ g, d.entry i g s) ≤ 28*t^2*0.51^2 * 1 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=L))] with s hs
    rw [mul_one]
    exact d.rotation.orbit.evaluation _ (d.disk i s hs)
  exact (integral_mono_ae (integrable_finset_sum univ h) a e).trans_eq
    ((integral_const_mul _ _).trans (congrArg (28*t^2*0.51^2 * ·) (arc_mass d.pos)))

theorem permutation (g : Fin 168) :
    ∑ i, (∫ s, d.entry i g s ∂arc L) =
      ∑ i ∈ range 21, energy L (X i) (Y i) := by
  simp only [d.transport]
  rw [← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp (d.perm g) (fun i : Fin 21 => energy L (X i) (Y i))

include d in
theorem invariant :
    (∑ i ∈ range 21, (∫ s, (X i s)^2 + (Y i s)^2 ∂arc L)) ≤ 21*L*0.51^2/6*t^2 := by
  have h := sum_le_sum (s := univ) (fun i _ => d.average i)
  rw [sum_comm] at h
  simp only [d.permutation,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change (∑ i ∈ range 21, energy L (X i) (Y i)) ≤ _
  push_cast at h
  linarith only [h]

include d in
theorem fourier : ∀ i ∈ range 21,
    (∫ s, (X i s)^2 + (Y i s)^2 ∂arc L) ≤ 0.665*t^2 :=
  fun i hi => (d.collars i hi).bound

#print axioms invariant
#print axioms fourier
end CoreData
end
end Klein.Core

