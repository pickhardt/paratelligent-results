import UTriangle

/-! The disk triangle is compact, and one vertex is the origin.
Its curved edge lies on the fixed locus of the third reflection. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 28000



open _root_.Metric

theorem region_zero : (0 : ℂ) ∈ region := by
  simp [region]

theorem region_compact : IsCompact region := by
  have a : IsClosed {z : ℂ | 0 ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
  have b : IsClosed {z : ℂ | 0 ≤ z.im} := isClosed_le continuous_const Complex.continuous_im
  have c : IsClosed {z : ℂ |
      2*(z.re+t eta*z.im) ≤ Real.sqrt (t eta^2-3)*(1+‖z‖^2)} := by
    apply isClosed_le <;> fun_prop
  convert (isCompact_closedBall (0:ℂ) 0.753).inter_right (a.inter (b.inter c)) using 1
  ext z
  simp only [Set.mem_inter_iff,mem_closedBall,dist_zero_right,Set.mem_setOf_eq]
  exact ⟨fun h => ⟨region_small h,h.2⟩,fun h => ⟨h.1.trans_lt (by norm_num),h.2⟩⟩

theorem side_fixed {z : ℂ} (hz : ‖z‖ < 1) :
    side z = z ↔ 2*(z.re+t eta*z.im) = Real.sqrt (t eta^2-3)*(1+‖z‖^2) := by
  have u : ‖-conj z‖ < 1 := by simpa using hz
  rw [side,act,div_eq_iff (j0.inside_den j0_unit u),Complex.ext_iff,Complex.sq_norm]
  simp only [Complex.normSq_apply,lowerRow,upper,alpha,beta,axis,trace,j0,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,Complex.neg_re,Complex.neg_im]
  constructor
  · intro h
    linear_combination -2 * h.1
  · intro h
    exact ⟨by linear_combination -h / 2,by ring⟩


def centered (z : ℂ) : Motion where
  origin := if ‖z‖ < 1 then z else 0
  phase := 1
  inside := by split <;> simp_all
  unit := norm_one

theorem centered_origin {z : ℂ} (h : z ∈ region) : (centered z).origin = z :=
  if_pos h.1

theorem centered_phase (z : ℂ) : (centered z).phase = 1 := rfl

theorem reduce_to_region (E : Set ℂ) (nz : ∀ z ∈ E, ‖z‖ < 1)
    (lo : ∃ z ∈ E, ∀ w ∈ E, ‖z‖ ≤ ‖w‖) (x : ∀ z ∈ E, -conj z ∈ E)
    (y : ∀ z ∈ E, conj z ∈ E) (j : ∀ z ∈ E, side z ∈ E) : ∃ z ∈ E, z ∈ region := by
  have right : ∃ z ∈ E, 0 ≤ z.re ∧ ∀ w ∈ E, ‖z‖ ≤ ‖w‖ := by
    obtain ⟨z,e,h⟩ := lo
    rcases le_total 0 z.re with p|p
    · exact ⟨z,e,p,h⟩
    · exact ⟨_,x z e,by simpa using p,by simpa using h⟩
  obtain ⟨z,e,p,h⟩ := right
  rcases le_total 0 z.im with q|q
  · exact ⟨z,e,in_region (nz z e) p q (h (side z) (j z e))⟩
  · have t := y z e
    refine ⟨_,t,in_region (nz _ t) (by simpa using p) (by simpa using q) ?_⟩
    rw [Complex.norm_conj]
    exact h _ (j _ t)

#print axioms centered
#print axioms reduce_to_region
#print axioms region_zero
#print axioms region_compact
#print axioms side_fixed
end
end Klein.Stability.Tiles.Triangulation.Hurwitz

