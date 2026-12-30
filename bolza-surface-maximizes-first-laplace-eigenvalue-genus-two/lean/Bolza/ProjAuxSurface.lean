import ProjAux
import ProjAuxLow

/-! # Location of the auxiliary pair in the spectrum

Only the auxiliary scalar law is needed beyond the central model.
The first triple and second quartet use their original polynomial
generator laws, since their projections fill both spectral windows.
-/
namespace Bolza.Quasi.Surface.Realization
open MeasureTheory Mirrors
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 17000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)
    (centered : Tube.Centered p) (iso : Isometric p q.orbit.mirrors)
    (law : Law q.orbit.mirrors (q.trials.e.function q.res) E)

def auxScalar (i : Fin 2) : Lp ℝ 2 (area ν) :=
  ‖q.trials.e.function q.res i‖⁻¹ • q.trials.e.function q.res i

theorem auxScalar_ae (i : Fin 2) :
    (q.auxScalar i : X → ℝ) =ᵐ[area ν] fun x =>
      ‖q.trials.e.function q.res i‖⁻¹ * q.trials.e.f i x := by
  filter_upwards [Lp.coeFn_smul ‖q.trials.e.function q.res i‖⁻¹ (q.trials.e.function q.res i),
    q.trials.e.function_ae q.res i] with x h k
  exact h.trans (congrArg (‖q.trials.e.function q.res i‖⁻¹ * ·) k)

include centered in
theorem aux_length_pos (i : Fin 2) : 0 < ‖q.trials.e.function q.res i‖ := by
  have h := (abs_norm_sub_norm_le _ _).trans
    (q.trials.e.scalar_glue_close q.res i (area_volume ν) centered.center)
  rw [q.aux_raw_norm centered i] at h
  have d : (fixedLoss Cub.actual).d ≤ 0.00000000004 := by
    nlinarith only [(fixedLoss Cub.actual).glue,Real.pi_lt_four]
  linarith only [(abs_le.mp h).1,d,Cub.actual.norms.2.1.1]

include centered law in
theorem aux_orthonormal : Orthonormal ℝ q.auxScalar := by
  refine ⟨fun i => ?_,fun i j h => ?_⟩
  · have hp := q.aux_length_pos centered i
    rw [auxScalar,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      inv_mul_cancel₀ hp.ne']
  · have z : ⟪q.trials.e.function q.res i,q.trials.e.function q.res j⟫_ℝ = 0 :=
      ((eAction q.orbit.mirrors law).scalar i j).trans (if_neg h)
    simp only [auxScalar,real_inner_smul_left,real_inner_smul_right,z,mul_zero]

include centered iso law in
theorem aux_spectral (i : Fin 2) (k : ℕ) (hk : k < 8) :
    ⟪q.res.b.fn k,q.auxScalar i⟫_ℝ = 0 := by
  rw [auxScalar,real_inner_smul_right]
  apply mul_eq_zero_of_right
  let a := eAction q.orbit.mirrors law
  have blocks (j : Fin 3) : q.res.b.Block q.res.lam (q.orbit.mirrors.pull j) :=
    q.res.block q.orbit.mirrors j (orthogonal_pull _ (iso j))
  let c := (q.cluster centered).some
  by_cases z : k = 0
  · subst k
    have fix (j : Fin 3) : q.orbit.mirrors.pull j (q.res.b.fn 0) = q.res.b.fn 0 := by
      apply Lp.ext
      filter_upwards [q.orbit.mirrors.pull_ae j (q.res.b.fn 0),
        (q.orbit.mirrors.mp j).quasiMeasurePreserving.ae q.res.constant,q.res.constant]
        with x e hx hx'
      exact e.trans (hx.trans hx'.symm)
    exact a.orthogonal_fixed _ (fix 1) (fix 2) i
  by_cases low : k < 4
  · exact c.auxiliary_first q.res.b a (tAction q.orbit.mirrors q.trials.lawT)
      rfl rfl (by change -(1/2:ℝ) ≠ 0; norm_num)
      (blocks 1) (blocks 2) ((q.input centered).hitsT c) i k (by omega) low
  exact c.auxiliary_second q.res.b a (uAction q.orbit.mirrors q.trials.lawU)
    rfl (blocks 1).twice (blocks 2) (blocks 1) ((q.input centered).hitsU c)
    i k (by omega) hk

#print axioms aux_length_pos
#print axioms aux_orthonormal
#print axioms aux_spectral
end
end Bolza.Quasi.Surface.Realization
