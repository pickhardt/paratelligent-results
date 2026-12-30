import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Complex.Basic

/-! # Transport of quadratic sections by a measurable isometry

The unit phase is the weight-two frame multiplier. Reflection
conjugates the product after undoing the frame change. The resulting
operator is real linear in both orientations. Its inverse reverses
the three operations in order. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Filter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 13000

private def orient (i : Fin 3) (v : ℂ) := if i = 1 then v else star v

private theorem continuous_orient (i : Fin 3) : Continuous (orient i) := by
  unfold orient
  by_cases h : i = 1
  · simp only [if_pos h]; exact continuous_id
  · simp only [if_neg h]; exact continuous_star

private theorem orient_norm (i : Fin 3) (v : ℂ) : ‖orient i v‖ = ‖v‖ := by
  unfold orient
  split
  · rfl
  · exact norm_star _

private theorem orient_involutive (i : Fin 3) (v : ℂ) : orient i (orient i v) = v := by
  unfold orient
  split
  · rfl
  · exact star_star _

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : X ≃ᵐ X) (mp : MeasurePreserving g μ μ)
    (r : X → ℂ) (hm : AEStronglyMeasurable r μ) (hu : ∀ x, ‖r x‖ = 1) (i : Fin 3)

include mp hm hu in
private theorem action_mem (u : Lp ℂ 2 μ) :
    MemLp (fun x => orient i (star (r x) * u (g x))) 2 μ := by
  have h := (Lp.memLp u).comp_measurePreserving mp
  refine h.mono ((continuous_orient i).comp_aestronglyMeasurable
    ((continuous_star.comp_aestronglyMeasurable hm).mul h.aestronglyMeasurable)) ?_
  exact ae_of_all _ fun x => by
    rw [orient_norm,norm_mul,norm_star,hu,one_mul]
    exact le_rfl

private def actionFn (u : Lp ℂ 2 μ) := (action_mem g mp r hm hu i u).toLp _

private theorem action_ae (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, actionFn g mp r hm hu i u x = orient i (star (r x)*u (g x)) :=
  (action_mem g mp r hm hu i u).coeFn_toLp

private def actionIso : Lp ℂ 2 μ →ₗᵢ[ℝ] Lp ℂ 2 μ where
  toFun := actionFn g mp r hm hu i
  map_add' := by
    intro u v
    apply Lp.ext
    filter_upwards [action_ae g mp r hm hu i (u+v),action_ae g mp r hm hu i u,
      action_ae g mp r hm hu i v,Lp.coeFn_add (actionFn g mp r hm hu i u)
        (actionFn g mp r hm hu i v),mp.quasiMeasurePreserving.ae (Lp.coeFn_add u v)]
      with x h a b c d
    rw [h,c,Pi.add_apply,a,b,d,Pi.add_apply,mul_add]
    unfold orient
    split
    · rfl
    · exact star_add _ _
  map_smul' := by
    intro a u
    apply Lp.ext
    filter_upwards [action_ae g mp r hm hu i (a • u), action_ae g mp r hm hu i u,
      Lp.coeFn_smul a (actionFn g mp r hm hu i u),
      mp.quasiMeasurePreserving.ae (Lp.coeFn_smul a u)] with x h k d e
    rw [h,RingHom.id_apply,d,Pi.smul_apply,k,e,Pi.smul_apply,mul_smul_comm]
    unfold orient
    split
    · rfl
    · rw [star_smul,star_trivial]
  norm_map' := by
    intro u
    have h : ∀ᵐ x ∂μ, ‖actionFn g mp r hm hu i u x‖ =
        ‖Lp.compMeasurePreserving g mp u x‖ := by
      filter_upwards [action_ae g mp r hm hu i u,Lp.coeFn_compMeasurePreserving u mp] with x a b
      rw [a,b,Function.comp_apply,orient_norm,norm_mul,norm_star,hu,one_mul]
    exact (le_antisymm
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.le))
      (Lp.norm_le_norm_of_ae_le (h.mono fun _ e => e.ge))).trans (Lp.norm_compMeasurePreserving u mp)

private theorem action_onto : Function.Surjective (actionIso g mp r hm hu i) := by
  intro u
  let V := fun x => r x * orient i (u x)
  have v : MemLp V 2 μ := by
    refine (Lp.memLp u).mono (hm.mul ((continuous_orient i).comp_aestronglyMeasurable
      (Lp.memLp u).aestronglyMeasurable)) ?_
    exact ae_of_all _ fun x => by simp only [V,norm_mul,hu,one_mul,orient_norm,le_refl]
  have w := v.comp_measurePreserving (MeasurePreserving.symm g mp)
  refine ⟨w.toLp _,?_⟩
  apply Lp.ext
  filter_upwards [action_ae g mp r hm hu i (w.toLp _),
    mp.quasiMeasurePreserving.ae w.coeFn_toLp] with x a b
  change actionFn g mp r hm hu i (w.toLp _) x = _
  have n := norm_ne_zero_iff.mp ((hu x).trans_ne one_ne_zero)
  rw [a,b,Function.comp_apply,g.symm_apply_apply]
  dsimp only [V]
  rw [show star (r x) = (r x)⁻¹ from (Complex.inv_eq_conj (hu x)).symm,
    inv_mul_cancel_left₀ n,orient_involutive]

def twist : Lp ℂ 2 μ ≃ₗᵢ[ℝ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (actionIso g mp r hm hu i) (action_onto g mp r hm hu i)

theorem twist_ae (u : Lp ℂ 2 μ) :
    ∀ᵐ x ∂μ, twist g mp r hm hu i u x =
      (if i = 1 then star (r x) * u (g x) else star (star (r x) * u (g x))) :=
  action_ae g mp r hm hu i u

#print axioms twist
#print axioms twist_ae
end
end Bolza.Quasi.Weight
