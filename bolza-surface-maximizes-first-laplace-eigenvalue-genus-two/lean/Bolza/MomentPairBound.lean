import MomentBase
import EighteenFirstReplace
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # Hölder bound for a coefficient and two fields

The coefficient is measured in the essential sup norm and the two
fields in the L² norm of the same measure. No bound on the total
measure is needed.
-/
namespace Bolza.Moment
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

structure Form (G : Type) [NormedAddCommGroup G] (K : ℝ) where
  eval : ℂ → G → G → ℝ
  cont : Continuous (fun x : ℂ × G × G => eval x.1 x.2.1 x.2.2)
  first : ∀ a d b c, eval (a+d) b c = eval a b c + eval d b c
  second : ∀ a b d c, eval a (b+d) c = eval a b c + eval a d c
  third : ∀ a b c d, eval a b (c+d) = eval a b c + eval a b d
  pos : 0 ≤ K
  bound : ∀ a b c, ‖eval a b c‖ ≤ K * (‖a‖ * (‖b‖ * ‖c‖))

namespace Form
variable {G X : Type} [NormedAddCommGroup G] [MeasurableSpace X] {K : ℝ}
    (F : Form G K) {μ : Measure X} (a : Lp ℂ ⊤ μ) (b c : Lp G 2 μ)

theorem estimate :
    Integrable (fun x => F.eval (a x) (b x) (c x)) μ ∧
    |∫ x, F.eval (a x) (b x) (c x) ∂μ| ≤ K * ‖a‖ * ‖b‖ * ‖c‖ := by
  let u (x : X) := ‖a x‖
  let v (x : X) := ‖b x‖
  let w (x : X) := ‖c x‖
  let f (x : X) := F.eval (a x) (b x) (c x)
  have m : AEStronglyMeasurable f μ :=
    F.cont.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable a).prodMk
      ((Lp.aestronglyMeasurable b).prodMk (Lp.aestronglyMeasurable c)))
  have u₀ : MemLp u ⊤ μ := (Lp.memLp a).norm
  have v₀ : MemLp v 2 μ := (Lp.memLp b).norm
  have w₀ : MemLp w 2 μ := (Lp.memLp c).norm
  have vw : MemLp (v • w) 1 μ := w₀.smul v₀
  have uvw : MemLp (u • (v • w)) 1 μ := vw.smul u₀
  have le : ∀ᵐ x ∂μ, ‖f x‖ ≤ K * ‖(u • (v • w)) x‖ := by
    apply Filter.Eventually.of_forall
    intro x
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,u,v,w,norm_mul,norm_norm] using F.bound (a x) (b x) (c x)
  refine ⟨memLp_one_iff_integrable.mp (uvw.of_le_mul m le),?_⟩
  have h : eLpNorm f 1 μ ≤ ENNReal.ofReal K *
      (eLpNorm a ⊤ μ * (eLpNorm b 2 μ * eLpNorm c 2 μ)) := by
    apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul le 1).trans
    apply mul_le_mul_of_nonneg_left _ bot_le
    have i := eLpNorm_smul_le_mul_eLpNorm (p:=⊤) (q:=1) (r:=1) vw.1 u₀.1
    have j := eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=2) (r:=1) w₀.1 v₀.1
    apply i.trans
    simp only [u,v,w,eLpNorm_norm] at j ⊢
    exact mul_le_mul_of_nonneg_left j bot_le
  have e := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (Lp.memLp a).eLpNorm_ne_top
      (ENNReal.mul_ne_top (Lp.memLp b).eLpNorm_ne_top (Lp.memLp c).eLpNorm_ne_top))) h
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_lintegral_norm f).trans
  simpa only [eLpNorm_one_eq_lintegral_enorm,ofReal_norm_eq_enorm,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal F.pos,Lp.norm_def,mul_assoc] using e

#print axioms estimate
end Form
end
end Bolza.Moment
