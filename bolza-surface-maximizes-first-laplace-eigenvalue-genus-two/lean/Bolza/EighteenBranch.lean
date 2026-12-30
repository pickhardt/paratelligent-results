import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Principal parts in square-root coordinates

The limits on the base are obtained by lifting to the punctured
parameter disk. The square root used in the lift can be chosen
arbitrarily, since its norm goes to zero on either sheet.
-/
namespace Bolza.Projective
open Filter Topology Bornology
noncomputable section
set_option maxHeartbeats 2000000

structure BranchCharts (S P : ℂ → ℂ) : Prop where
  localFinite : ∀ a, P a = 0 → ∃ F : ℂ → ℂ, ContinuousAt F 0 ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), 4*t^4*S (a+t^2) = 3/2+t^2*F t
  localInfinity : ∃ F : ℂ → ℂ, ContinuousAt F 0 ∧
    ∀ᶠ t in 𝓝[≠] (0:ℂ), 4*((t^2)⁻¹)^2*S ((t^2)⁻¹) = 3/2+t^2*F t

private theorem root_limit (r : ℂ → ℂ) (hr : ∀ z, (r z)^2 = z) :
    Tendsto r (𝓝[≠] 0) (𝓝[≠] 0) := by
  have h : Tendsto r (𝓝 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε he
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) (sq_pos_of_pos he)] with z hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    rw [dist_zero_right]
    have k : ‖r z‖^2 < ε^2 := by rwa [← norm_pow,hr]
    nlinarith only [k,he]
  refine tendsto_nhdsWithin_iff.mpr ⟨h.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z ≠ 0 at hz
  change r z ≠ 0
  intro e
  exact hz (by rw [← hr z, e]; norm_num)

private theorem descend (G F : ℂ → ℂ) (hf : ContinuousAt F 0)
    (h : ∀ᶠ t in 𝓝[≠] (0:ℂ), 4 * G (t^2) = 3/2+t^2*F t) :
    Tendsto G (𝓝[≠] 0) (𝓝 (3/8)) := by
  have roots (z : ℂ) : ∃ t : ℂ, t^2 = z := by
    by_cases hz : z = 0
    · exact ⟨0,by rw [hz]; norm_num⟩
    · refine ⟨Complex.exp (Complex.log z/2), ?_⟩
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]
  choose r hr using roots
  have hr' := root_limit r hr
  have c : ContinuousAt (fun t : ℂ => (3/2+t^2*F t)/4) 0 := by fun_prop
  have k := c.tendsto.comp (hr'.mono_right nhdsWithin_le_nhds)
  change Tendsto (fun z => (3/2+(r z)^2*F (r z))/4) (𝓝[≠] 0)
    (𝓝 ((3/2+(0:ℂ)^2*F 0)/4)) at k
  rw [show ((3/2+(0:ℂ)^2*F 0)/4) = 3/8 by ring] at k
  apply k.congr'
  filter_upwards [hr'.eventually h] with z hz
  rw [← hz, hr]
  ring

namespace BranchCharts
variable {S P : ℂ → ℂ} (h : BranchCharts S P)
include h

theorem finite (a : ℂ) (ha : P a = 0) :
    Tendsto (fun z => (z-a)^2*S z) (𝓝[≠] a) (𝓝 (3/8)) := by
  obtain ⟨F,hf,e⟩ := h.localFinite a ha
  have k := descend (fun z => z^2*S (a+z)) F hf (by
    filter_upwards [e] with t ht
    rw [← ht]
    ring)
  have sub : Tendsto (fun z => z-a) (𝓝[≠] a) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [sub_self] using
        ((tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto (fun z => z) (𝓝[≠] a) (𝓝 a)).sub_const a)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_ne_zero.mpr hz
  simpa only [Function.comp_def,add_sub_cancel] using k.comp sub

theorem infty :
    Tendsto (fun z => z^2*S z) (cobounded ℂ) (𝓝 (3/8)) := by
  obtain ⟨F,hf,e⟩ := h.localInfinity
  have k := descend (fun z => (z⁻¹)^2*S (z⁻¹)) F hf (by
    filter_upwards [e] with t ht
    rw [← ht]
    ring)
  simpa only [Function.comp_def, inv_inv] using k.comp (tendsto_inv₀_cobounded' (α := ℂ))

#print axioms finite
#print axioms infty
end BranchCharts
end
end Bolza.Projective
