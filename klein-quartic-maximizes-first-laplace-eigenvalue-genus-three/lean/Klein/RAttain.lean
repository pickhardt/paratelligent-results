import RPlace
import RMinimum

/-! The split representation realizes the extremal arithmetic trace by
a nontrivial disk motion. The statement concerns the arithmetic subgroup
itself and requires no identification with the deck group. -/
namespace Klein.Stability.Tiles.Triangulation
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

namespace Hurwitz

theorem represented (q : Hurwitz) {e : ℝ} (hs : 3 ≤ t e^2) (h : q.nrd e = 1) :
    ∃ f : Motion, q.Represents e f := by
  have id := (q.matrix_norm hs).trans h
  have b : ‖q.beta e‖ < ‖q.alpha e‖ := by
    by_contra! le
    linarith only [id,pow_le_pow_left₀ (norm_nonneg _) le 2]
  have p := (norm_nonneg _).trans_lt b
  have origin : ‖q.beta e / conj (q.alpha e)‖ < 1 := by
    rw [norm_div,Complex.norm_conj]
    exact (div_lt_one p).mpr b
  have unit : ‖q.alpha e / conj (q.alpha e)‖ = 1 := by
    rw [norm_div,Complex.norm_conj,div_self p.ne']
  exact ⟨⟨_,_,origin,unit⟩,h,rfl,rfl⟩

theorem attained {e : ℝ} (he : cubic e = 0) (hs : 3 ≤ t e^2) (hp : 1 < e) :
    ∃ f : Motion, (∃ q : Hurwitz, q.principal.Represents e f) ∧
      (f.origin ≠ 0 ∨ f.phase ≠ 1) ∧ f.halfTraceSq = (2+3*e+e^2)^2/4 := by
  obtain ⟨n,tq⟩ := shortElement_spec e he
  obtain ⟨f,h⟩ := shortElement.principal.represented hs n
  have tr := shortElement.principal.at_split hs h
  rw [tq,neg_sq] at tr
  refine ⟨f,⟨shortElement,h⟩,?_,tr⟩
  by_contra! same
  have id : f.halfTraceSq = 1 := by norm_num [Motion.halfTraceSq,same.1,same.2]
  have lower : 5 ≤ 2+3*e+e^2 := by linarith only [hp,sq_nonneg e]
  linarith only [id,tr,pow_le_pow_left₀ (by norm_num) lower 2]

#print axioms attained
end Hurwitz
end
end Klein.Stability.Tiles.Triangulation
