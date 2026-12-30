import WAction
import WBochner
import WNormLaw

/-! # Exact frame laws of the harmonic weights

Each row of a generator matrix has one nonzero entry, equal to ±1.
Projection commutes with the real isometry on sections. This preserves
the row identities and gives equal norms at the two ends of each
signed relation, so normalization preserves the same phase. -/
namespace Bolza.Quasi.Weight
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 12500

private theorem signed_row (i j : Fin 3) :
    ∃ (k : Fin 3) (s : ℝ), ‖s‖ = 1 ∧ ∀ v, axes i v j = s • v k := by
  fin_cases i <;> fin_cases j
  · exact ⟨0,1,norm_one,fun v => (one_smul ℝ (v 0)).symm⟩
  · exact ⟨1,-1,by simp,fun v => (neg_one_smul ℝ (v 1)).symm⟩
  · exact ⟨2,1,norm_one,fun v => (one_smul ℝ (v 2)).symm⟩
  · exact ⟨1,1,norm_one,fun v => (one_smul ℝ (v 1)).symm⟩
  · exact ⟨0,-1,by simp,fun v => (neg_one_smul ℝ (v 0)).symm⟩
  · exact ⟨2,-1,by simp,fun v => (neg_one_smul ℝ (v 2)).symm⟩
  · exact ⟨2,1,norm_one,fun v => (one_smul ℝ (v 2)).symm⟩
  · exact ⟨1,-1,by simp,fun v => (neg_one_smul ℝ (v 1)).symm⟩
  · exact ⟨0,1,norm_one,fun v => (one_smul ℝ (v 0)).symm⟩

private theorem twist_iff (i : Fin 3) {a v w : ℂ} (ha : ‖a‖ = 1) :
    (if i = 1 then star a * v else star (star a * v)) = w ↔
    v = a * (if i = 1 then w else star w) := by
  have n : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  rw [show star a = a⁻¹ from (Complex.inv_eq_conj ha).symm]
  have inv_rule (u : ℂ) : a⁻¹ * v = u ↔ v = a * u := by
    constructor
    · intro hu
      rw [← hu,mul_inv_cancel_left₀ n]
    · intro hv
      rw [hv,inv_mul_cancel_left₀ n]
  by_cases h : i = 1
  · rw [if_pos h,if_pos h,inv_rule]
  rw [if_neg h,if_neg h,← inv_rule]
  exact ⟨fun e => by rw [← e,star_star],fun e => by rw [e,star_star]⟩

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : Fin 3 → X ≃ᵐ X) (mp : ∀ i, MeasurePreserving (g i) μ μ)
    (r : Fin 3 → X → ℂ) (hm : ∀ i, AEStronglyMeasurable (r i) μ)
    (hu : ∀ i x, ‖r i x‖ = 1)
    (d : Lowering (Lp ℂ 2 μ) (Lp ℂ 2 μ))
    (raw : Fin 3 → Lp ℂ 2 μ)
    (hInv : ∀ i u, twist (g i) (mp i) (r i) (hm i) (hu i) i u ∈ d.harmonic ↔
      u ∈ d.harmonic)
    (hRaw : ∀ i, ∀ᵐ x ∂μ, ∀ j, raw j (g i x) = r i x * move i (fun k => raw k x) j)

include hRaw in
private theorem transport_move (T : Lp ℂ 2 μ → Lp ℂ 2 μ)
    (signed : ∀ (i : Fin 3) (u v : Lp ℂ 2 μ) (s : ℝ), ‖s‖ = 1 →
      twist (g i) (mp i) (r i) (hm i) (hu i) i u = s • v →
      twist (g i) (mp i) (r i) (hm i) (hu i) i (T u) = s • T v) (i : Fin 3) :
    ∀ᵐ x ∂μ, ∀ j, T (raw j) (g i x) = r i x * move i (fun k => T (raw k) x) j := by
  apply ae_all_iff.mpr
  intro j
  obtain ⟨k,s,h,e⟩ := signed_row i j
  have eq : twist (g i) (mp i) (r i) (hm i) (hu i) i (raw j) = s • raw k := by
    apply Lp.ext
    filter_upwards [hRaw i,twist_ae (g i) (mp i) (r i) (hm i) (hu i) i (raw j),
      Lp.coeFn_smul s (raw k)] with x a b c
    rw [b,c,Pi.smul_apply,twist_iff i (hu i x),a j,move,e]
  have t := signed i _ _ s h eq
  filter_upwards [twist_ae (g i) (mp i) (r i) (hm i) (hu i) i (T (raw j)),
    Lp.coeFn_smul s (T (raw k))] with x a b
  rw [t,b,Pi.smul_apply] at a
  rw [move,e,← twist_iff i (hu i x)]
  exact a.symm

include hRaw hInv in
theorem projected_move (i : Fin 3) :
    ∀ᵐ x ∂μ, ∀ j, d.project (raw j) (g i x) =
      r i x * move i (fun k => d.project (raw k) x) j :=
  transport_move g mp r hm hu raw hRaw d.project
    (fun k _ _ _ _ e => d.signed _ (hInv k) e) i

include hRaw hInv in
theorem normalized_move (i : Fin 3) :
    ∀ᵐ x ∂μ, ∀ j, (‖d.project (raw j)‖⁻¹ • d.project (raw j) : Lp ℂ 2 μ) (g i x) =
      r i x * move i
        (fun k => (‖d.project (raw k)‖⁻¹ • d.project (raw k) : Lp ℂ 2 μ) x) j := by
  refine transport_move g mp r hm hu raw hRaw
    (fun u => ‖d.project u‖⁻¹ • d.project u) ?_ i
  intro k u v s hs t
  have e := d.signed _ (hInv k) t
  have n := congrArg norm e
  rw [LinearIsometryEquiv.norm_map,norm_smul,hs,one_mul] at n
  dsimp only
  rw [map_smul,e,n,smul_comm]

#print axioms projected_move
#print axioms normalized_move
end
end Bolza.Quasi.Weight
