import ProjAuxPatch
import ProjAuxNorm
import NineteenColumns

/-! # The gradients of glued trial functions

The scalar norm is taken in the surface area measure. The complex
gradient is the conjugate of the real two-vector in the centered frame,
in accordance with the Wirtinger convention on the base triangle.
-/
namespace Bolza.Quasi.Surface
open Lens MeasureTheory Radial Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
variable {X : Type} [MeasurableSpace X]
    {p : X → ℂ → X} {μ : Measure X} {t : Family} {d : ℕ}

theorem l2_bound_of_uniform [IsFiniteMeasure μ] {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V]
    (vol : μ.real Set.univ = 4*Real.pi) (v : Lp V 2 μ) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, ‖v x‖ ≤ b) : ‖v‖ ≤ Real.sqrt (4*Real.pi)*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← real_inner_self_eq_norm_sq,L2.inner_def]
  calc
    _ ≤ ∫ _x : X, b^2 ∂μ := by
      apply integral_mono_ae (L2.integrable_inner v v) (integrable_const _)
      filter_upwards [h] with x hx
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    _ = _ := by rw [integral_const,smul_eq_mul,vol]

namespace Join
variable (a : Join μ p t d)

/-- The unglued gradient is taken from the central polynomial of
the same partition of unity used to define the glued function. -/
def PieceGradient (i : Fin d) (N : ℝ) (u : Lp ℂ 2 μ) : Prop :=
  ∀ᵐ x ∂μ, ∃ q : Pieces t, a.raw i x = q.P 0 ∧
    (chart p (a.f i) x =ᶠ[𝓝 0] fun z => q.num z / q.den z) ∧
    N • u x = star (chartJet q.P).g

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [IsFiniteMeasure μ]
    (s : Resolution μ p) (i : Fin d)
    (hm : AEStronglyMeasurable (fun x => star (grad p (a.f i) x)) μ)

include s in
theorem grad_mem (hm : AEStronglyMeasurable (fun x => star (grad p (a.f i) x)) μ) :
    MemLp (fun x => star (grad p (a.f i) x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [norm_star] using continuous_int (μ:=μ) (s.calculus.intrinsic _ (a.smooth i)).2.1

def glueGrad : Lp ℂ 2 μ :=
  (a.grad_mem s i hm).toLp (fun x => star (grad p (a.f i) x))

theorem glueGrad_ae :
    (a.glueGrad s i hm : X → ℂ) =ᵐ[μ] fun x => star (grad p (a.f i) x) :=
  MemLp.coeFn_toLp _

def unitGrad : Lp ℂ 2 μ := ‖a.function s i‖⁻¹ • a.glueGrad s i hm

theorem unitGrad_ae :
    (a.unitGrad s i hm : X → ℂ) =ᵐ[μ] fun x =>
      ‖a.function s i‖⁻¹ • star (grad p (a.f i) x) := by
  filter_upwards [Lp.coeFn_smul ‖a.function s i‖⁻¹ (a.glueGrad s i hm),a.glueGrad_ae s i hm]
    with x h k
  exact h.trans (congrArg (‖a.function s i‖⁻¹ • ·) k)

theorem scalar_glue_close (vol : μ.real Set.univ = 4*Real.pi) (centered : ∀ x, p x 0=x) :
    ‖a.function s i - a.poly i‖ ≤ (fixedLoss Cub.actual).d := by
  apply l2_bound_of_uniform vol _ 0.00000000001 (by norm_num)
  filter_upwards [a.representatives s centered i,Lp.coeFn_sub (a.function s i) (a.poly i)]
    with z hz he
  obtain ⟨l,h,k,_⟩ := hz
  rw [he,Pi.sub_apply,h,k,add_sub_cancel_left,Real.norm_eq_abs]
  exact l.glue_bound t

theorem gradient_glue_close (vol : μ.real Set.univ = 4*Real.pi) (N : ℝ) (u : Lp ℂ 2 μ)
    (hp : a.PieceGradient i N u) :
    ‖a.glueGrad s i hm - N • u‖ ≤ (fixedLoss Cub.actual).g := by
  apply l2_bound_of_uniform vol _ (100*0.00000000001+0.0000000006) (by norm_num)
  filter_upwards [hp,a.glueGrad_ae s i hm,Lp.coeFn_sub (a.glueGrad s i hm) (N • u),
    Lp.coeFn_smul N u] with x hx h e k
  obtain ⟨q,_,f,g⟩ := hx
  rw [e,Pi.sub_apply,h,k,Pi.smul_apply,g]
  exact q.slope_bound f

theorem unitGrad_close (vol : μ.real Set.univ = 4*Real.pi) (centered : ∀ x, p x 0=x)
    (N : ℝ) (u : Lp ℂ 2 μ) (hN : 0.39 ≤ N) (hpoly : ‖a.poly i‖ = N)
    (hu : ‖u‖ ≤ 3) (hp : a.PieceGradient i N u) :
    ‖a.unitGrad s i hm - u‖ ≤ (fixedLoss Cub.actual).e := by
  apply normalized_slope Cub.actual _ _ _ N hN hu _ (a.gradient_glue_close s i hm vol N u hp)
  rw [← hpoly]
  exact (abs_norm_sub_norm_le _ _).trans (a.scalar_glue_close s i vol centered)

#print axioms scalar_glue_close
#print axioms gradient_glue_close
#print axioms unitGrad_close
end Join
end
end Bolza.Quasi.Surface
