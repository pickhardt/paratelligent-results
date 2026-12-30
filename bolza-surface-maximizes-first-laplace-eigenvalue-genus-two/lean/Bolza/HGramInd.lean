import HReadJet
import HSheetNorm

/-! Independence of the two affine one-forms in the area inner product.
On the regular locus their common scalar factor is nonzero. A nonzero
linear polynomial in the base coordinate vanishes on at most one fiber,
which has zero area. -/
namespace Bolza.Crossing
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

theorem raw_independent {X : Geo.Moduli} (M : Uniformized X) {t : M.Y.Curve → ℂ}
    (charts : AffineCharts M.cover M.Y.f M.Y.aff t) (a : Fin 2 → OneForm M.centered)
    (values : ∀ z w : ℂ, w^2 = M.Y.f z → w ≠ 0 → ∀ i,
      (a i).value (M.Y.aff (z,w)) = t (M.Y.aff (z,w)) * (if i = 0 then 1 else z) / w)
    (v : Fin 2 → ℂ) (zero : ∀ᵐ x ∂M.ν, ∑ i, v i * (a i).value x = 0) : v = 0 := by
  haveI := M.prob
  haveI := M.diffuse
  have h : M.SheetCharts t := charts
  have avoid := (M.canonicalSheets h).avoid (-v 0 / v 1)
  obtain ⟨x,e,reg,ne⟩ := (zero.and ((regular_ae M.ν).and avoid)).exists
  obtain ⟨z,w,r,n,rfl⟩ := reg
  rw [Stereo.graph_base r] at ne
  have u := M.sheet_nonzero h z w r n
  rw [Fin.sum_univ_two,values z w r n,values z w r n,if_pos rfl,
      if_neg (by decide : (1:Fin 2) ≠ 0)] at e
  have eq : v 0 + v 1 * z = 0 := by
    apply (mul_eq_zero.mp (show t (M.Y.aff (z,w)) * (v 0 + v 1 * z) = 0 from
      by field_simp [n] at e; linear_combination e)).resolve_left u
  have one : v 1 = 0 := by
    by_contra nz
    apply ne
    rw [eq_div_iff nz]
    linear_combination eq
  have first : v 0 = 0 := by simpa [one] using eq
  funext i
  fin_cases i
  · exact first
  · exact one

#print axioms raw_independent
end
end Bolza.Crossing
