import ProjAuxSurface
import NineteenDistance
import NineteenJetPower

/-! # Dirichlet energy on the auxiliary plane

Green's formula and the spectral resolution identify the gradient
energy with a weighted sum of squared coefficients. All eight low
coefficients vanish identically on this plane.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {p : X → ℂ → X} {μ : Measure X}

theorem Resolution.complement_energy [IsFiniteMeasure μ] (s : Resolution μ p)
    {u : Lp ℝ 2 μ} {f : X → ℝ} (hf : C2 p f) (e : (u : X → ℝ) =ᵐ[μ] f)
    (low : ∀ j, j < 8 → ⟪s.b.fn j,u⟫_ℝ = 0) :
    s.lam 7 * ‖u‖^2 ≤ ∫ x, ‖grad p f x‖^2 ∂μ := by
  let w := s.calculus.weak (ν:=μ) hf
  have h := ltwo (μ:=μ) (s.calculus.intrinsic _ hf).2.2
  let v := h.toLp (lap p f)
  have ev : (v : X → ℝ) =ᵐ[μ] lap p f := h.coeFn_toLp
  have coef : ∀ k, ⟪s.b.fn k,v⟫_ℝ = withZero s.lam k * ⟪s.b.fn k,u⟫_ℝ :=
    (s.integration μ).coefficient w e ev
  have energy : ⟪u,v⟫_ℝ = ∫ x, ‖grad p f x‖^2 ∂μ := by
    rw [Integration.pairing e ev,(w.green f (grad p f) w.smooth).2.2]
    simp only [real_inner_self_eq_norm_sq]
  rw [← energy]
  apply hasSum_le _ ((s.b.norm_sq_sum u).mul_left (s.lam 7)) (s.b.dirichlet_sum u v coef)
  intro j
  by_cases k : j < 8
  · simp only [low j k,sq,zero_mul,mul_zero,le_refl]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  cases j with
  | zero => omega
  | succ i => exact s.ordered (show 7 ≤ i by omega)

namespace Realization
variable [T2Space X] {ν : Measure X} [IsProbabilityMeasure ν]
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)
    (centered : Tube.Centered p) (iso : Isometric p q.orbit.mirrors)
    (law : Mirrors.Law q.orbit.mirrors (q.trials.e.function q.res) Mirrors.E)

def auxRep (i : Fin 2) (x : X) :=
  ‖q.trials.e.function q.res i‖⁻¹ * q.trials.e.f i x

theorem auxRep_smooth (i : Fin 2) : C2 p (q.auxRep i) := fun x =>
  contDiffAt_const.mul (q.trials.e.smooth i x)

theorem aux_gradient_ae (i : Fin 2)
    (hm : AEStronglyMeasurable (fun x => star (grad p (q.trials.e.f i) x)) (area ν)) :
    (q.trials.e.unitGrad q.res i hm : X → ℂ) =ᵐ[area ν] fun x => star (grad p (q.auxRep i) x) := by
  filter_upwards [q.trials.e.unitGrad_ae q.res i hm] with x h
  have k : grad p (q.auxRep i) x =
      ‖q.trials.e.function q.res i‖⁻¹ • grad p (q.trials.e.f i) x := by
    change (Lens.chartJet (fun z => ‖q.trials.e.function q.res i‖⁻¹ *
      chart p (q.trials.e.f i) x z)).g = _
    rw [Lens.chartJet_mul contDiffAt_const (q.trials.e.smooth i x),
      (Lens.AtJet.constant ‖q.trials.e.function q.res i‖⁻¹).2]
    simp only [Lens.Jet.mul,smul_zero,add_zero]
    rfl
  simp only [h,k,star_smul,star_trivial]

def auxCombo (a b : ℝ) : Lp ℝ 2 (area ν) := a • q.auxScalar 0 + b • q.auxScalar 1

theorem aux_combo_ae (a b : ℝ) :
    (q.auxCombo a b : X → ℝ) =ᵐ[area ν] fun y => a*q.auxRep 0 y + b*q.auxRep 1 y := by
  filter_upwards [Lp.coeFn_add (a • q.auxScalar 0) (b • q.auxScalar 1),
    Lp.coeFn_smul a (q.auxScalar 0),Lp.coeFn_smul b (q.auxScalar 1),
    q.auxScalar_ae 0,q.auxScalar_ae 1] with y e i j m n
  change (a • q.auxScalar 0 + b • q.auxScalar 1) y = _
  rw [e,Pi.add_apply,i,j,Pi.smul_apply,Pi.smul_apply,m,n]
  rfl

include centered law in
theorem aux_power (a b : ℝ) : ‖q.auxCombo a b‖^2 = a^2+b^2 := by
  have k := q.aux_orthonormal centered law
  rw [← real_inner_self_eq_norm_sq]
  simp only [auxCombo,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    orthonormal_iff_ite.mp k]
  norm_num
  ring

include centered law in
theorem aux_mass (a b : ℝ) :
    (∫ y, (a*q.auxRep 0 y + b*q.auxRep 1 y)^2 ∂area ν) = a^2+b^2 := by
  have h := q.aux_combo_ae a b
  simp only [sq]
  rw [← Integration.pairing h h,real_inner_self_eq_norm_sq,q.aux_power centered law]
  ring

include centered iso law in
theorem aux_energy (a b : ℝ) :
    6 * (a^2 + b^2) ≤
      ∫ x, ‖grad p (fun y => a*q.auxRep 0 y + b*q.auxRep 1 y) x‖^2 ∂area ν := by
  have rep := q.aux_combo_ae a b
  have reg : C2 p (fun y => a*q.auxRep 0 y + b*q.auxRep 1 y) := fun x =>
    (contDiffAt_const.mul (q.auxRep_smooth 0 x)).add (contDiffAt_const.mul (q.auxRep_smooth 1 x))
  have low (j : ℕ) (hj : j < 8) : ⟪q.res.b.fn j,q.auxCombo a b⟫_ℝ = 0 := by
    simp only [auxCombo,inner_add_right,real_inner_smul_right,
      q.aux_spectral centered iso law 0 j hj,q.aux_spectral centered iso law 1 j hj,
      mul_zero,add_zero]
  have ge : 6 ≤ q.res.lam 7 := by
    let c := (q.cluster centered).some
    exact le_of_not_gt (fun e => (show ¬ (7:ℕ) < 7 by decide) ((c.seven 7).mp ((c.low 7).mp e.le)))
  rw [← q.aux_power centered law a b]
  exact (mul_le_mul_of_nonneg_right ge (sq_nonneg _)).trans
    (q.res.complement_energy reg rep low)

#print axioms aux_gradient_ae
#print axioms aux_mass
#print axioms aux_energy
end Realization
end
end Bolza.Quasi.Surface
