import QVSheet
import QVCompact
import QVFourier
import QVGrowth

/-! A largest summand in each Fourier moment comes from another
sheet over the same parameter. Applying the real inequalities on
that sheet avoids any choice of a local branch of the seventh root. -/
namespace Klein.Stability.Tiles.Triangulation
open Finset Symmetry.Canonical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 28000
namespace CyclicCover

private theorem largest (f : Fin 7 → ℂ) :
    ∃ k, ‖∑ j, f j‖ ≤ 7 * ‖f k‖ := by
  obtain ⟨k,_,e⟩ := exists_max_image univ (fun i => ‖f i‖) univ_nonempty
  refine ⟨k,le_trans (norm_sum_le _ _) ?_⟩
  simpa using sum_le_card_nsmul univ (fun i => ‖f i‖) ‖f k‖ e

section
variable (H : Triple → ℂ) (C : ℝ) (b : Bounded H C) (w : ℂ) (hw : w^7=1)
    {u y z : ℂ} (s : Sheet u y z)
include b hw s

private theorem dominant (j : Fin 7) :
    ∃ v t, Sheet u v t ∧ 0 < ‖mon j v t‖ ∧
      ‖moment H w j y z‖^7 * ‖mon j v t‖^7 ≤
      (7*C)^7 * (max 1 (max ‖v‖ ‖t‖))^14 := by
  obtain ⟨k,hk⟩ := largest (fun k => H ![1,w^k.val*y, ((w^k.val)⁻¹)^2*z] /
    mon j (w^k.val*y) (((w^k.val)⁻¹)^2*z))
  let v := w^k.val*y
  let t := ((w^k.val)⁻¹)^2*z
  have a : Sheet u v t := s.rotate (v:=w^k.val) (by rw [pow_right_comm,hw,one_pow])
  have hn : 0 < ‖mon j v t‖ := by
    rw [norm_pos_iff]
    fin_cases j <;> simp [mon,a.first,a.last]
  refine ⟨v,t,a,hn,?_⟩
  change ‖moment H w j y z‖ ≤ 7 * ‖H ![1,v,t] / mon j v t‖ at hk
  rw [norm_div,← mul_div_assoc,le_div_iff₀ hn] at hk
  have h : ‖H ![1,v,t]‖ ≤ C * (max 1 (max ‖v‖ ‖t‖))^2 := by
    simpa [size] using b.2 _ a.lies
  have e := le_trans hk (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 7))
  rw [← mul_assoc] at e
  rw [← mul_pow,show 14 = 2 * 7 by decide,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) e 7

omit b hw s in
private theorem numbers {u v t : ℂ} (q : Sheet u v t) :
    ‖u‖ ≤ ‖u+1‖ + 1 ∧ ‖u+1‖ ≤ ‖u‖+1 ∧ 1 ≤ ‖u‖+‖u+1‖ ∧
    ‖v‖^7 = 1/(‖u‖^2*‖u+1‖) ∧ ‖t‖^7 = ‖u+1‖^2/‖u‖^3 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using norm_sub_le (u+1) 1
  · simpa using norm_add_le u 1
  · simpa [add_comm] using norm_sub_le (u+1) u
  · simpa [rhs,norm_div,norm_mul,norm_pow] using congrArg (fun x : ℂ => ‖x‖) q.e
  · simpa [norm_div,norm_pow] using congrArg (fun x : ℂ => ‖x‖) q.seventh

end

theorem bound_moment (H : Triple → ℂ) (C : ℝ) (b : Bounded H C) (w : ℂ) (hw : w^7=1)
    (j : Fin 7) {u y z : ℂ} (s : Sheet u y z) :
    ‖moment H w j y z‖^7 ≤
      (7*C)^7 * 65536 * (1 + ‖u‖^6 + (‖u‖⁻¹)^6 + (‖u+1‖⁻¹)^6) := by
  obtain ⟨v,t,q,hn,hm⟩ := dominant H C b w hw s j
  obtain ⟨a,b',c,d,e⟩ := numbers q
  have h := sheet_growth _ _ _ _ (norm_pos_iff.mpr q.a) (norm_pos_iff.mpr q.b)
    (norm_pos_iff.mpr q.first) (norm_pos_iff.mpr q.last) a b' c d e ‖mon j v t‖
    (by fin_cases j <;> simp [mon,norm_pow,norm_mul,norm_div])
  have hc := b.1
  apply le_of_mul_le_mul_right _ (pow_pos hn 7)
  refine le_trans hm ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using h) (by positivity)

theorem bound_last (H : Triple → ℂ) (C : ℝ) (b : Bounded H C) (w : ℂ) (hw : w^7=1)
    {u y z : ℂ} (s : Sheet u y z) (big : 2 ≤ ‖u‖) :
    ‖u‖ * ‖moment H w 6 y z‖^7 ≤ (7*C)^7 * 65536 := by
  obtain ⟨v,t,q,hn,hm⟩ := dominant H C b w hw s 6
  obtain ⟨a,b',c,d,e⟩ := numbers q
  have h := flux_last _ _ _ _ (norm_pos_iff.mpr q.a) (norm_pos_iff.mpr q.b)
    (norm_pos_iff.mpr q.first) (norm_pos_iff.mpr q.last) a b' c d e big
  have hc := b.1
  apply le_of_mul_le_mul_right _ (pow_pos hn 7)
  rw [mul_assoc,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by simpa [mon,norm_div] using h) (by positivity)

#print axioms bound_moment
#print axioms bound_last
end CyclicCover
end
end Klein.Stability.Tiles.Triangulation
