import XTurnPhase

/-! # The chart transition sends the outgoing tangent to the reversed tangent

One reflection acts by conjugation in its unit tangent frame. A pair
therefore acts by the square of the relative tangent. At an odd-order
vertex the change of outgoing wall contributes the final factor. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Klein.Column

private theorem real_reflection (L : ℂ →L[ℝ] ℂ) (d : ℂ) (p : d * conj d = 1)
    (t : L d = d) (n : L (Complex.I * d) = -(Complex.I * d)) (v : ℂ) :
    L v = d^2 * conj v := by
  let w := v * conj d
  have r : w * d = v := by
    unfold w
    rw [mul_assoc,mul_comm (conj d),p,mul_one]
  have e : w.re • d + w.im • (Complex.I * d) = v := by
    rw [Complex.real_smul,Complex.real_smul,← mul_assoc,← add_mul,Complex.re_add_im,r]
  have f : (w.re:ℂ) - w.im * Complex.I = conj w := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  calc
    L v = L (w.re • d + w.im • (Complex.I * d)) := congrArg L e.symm
    _ = conj w * d := by
      rw [map_add,map_smul,map_smul,t,n,Complex.real_smul,Complex.real_smul,← f]
      ring
    _ = d^2 * conj v := by rw [show w = v * conj d by rfl,map_mul,starRingEnd_self_apply]; ring

theorem change_diff (s : Wall) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℝ (Glass.change s) z := by
  have d : DifferentiableAt ℝ (fun x : ℂ => conj x) z :=
    Complex.conjCLE.toContinuousLinearEquiv.differentiableAt
  by_cases h : s = 2
  · have nz : conj z - (ht:ℂ) ≠ 0 := by
      intro e
      rw [← Complex.norm_conj z,sub_eq_zero.mp e,Complex.norm_real,Real.norm_eq_abs] at hz
      linarith only [(abs_lt.mp hz).2,height.1]
    simp only [Glass.change,h,if_true,Glass.invCircle]
    have a : DifferentiableAt ℝ (fun x : ℂ => (conj x - ht)⁻¹) z :=
      (d.sub_const (ht:ℂ)).inv nz
    change DifferentiableAt ℝ (fun x : ℂ => (ht:ℂ) + (geoRad:ℂ)^2 / (conj x - ht)) z
    simp only [div_eq_mul_inv]
    exact (differentiableAt_const _).add ((differentiableAt_const _).mul a)
  · have e : Glass.change s = fun x => ray s * conj x := by
      funext x
      simp [Glass.change,h]
    rw [e]
    exact (differentiableAt_const _).mul d

private theorem change_derivative (s : Wall) (u : Bool) (v : ℂ) :
    fderiv ℝ (Glass.change s) (pt s (endY u)) v =
      unitDir s false (endY u) ^ 2 * conj v := by
  have d := change_diff s (end_in s u)
  have m (b : Bool) : fderiv ℝ (Glass.change s) (pt s (endY u)) (unitDir s b (endY u)) =
      Glass.reflectDir b (unitDir s b (endY u)) :=
    (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine _ _) (by simp)).unique
      (Glass.transport s _ b).2
  have n := m true
  rw [tangent_quarter] at n
  exact real_reflection _ _ (tangent_prod s (endY u)) (m false) n v

theorem spin_differential (s : Wall) (u : Bool) (k : ℕ) :
    let z := pt s (endY u)
    let F := spinMap s (incident s u) k
    F z = z ∧ DifferentiableAt ℝ F z ∧
    ∀ v, fderiv ℝ F z v = relativeTangent s u ^ (2*k) * v := by
  intro z
  induction k with
  | zero =>
    refine ⟨rfl,differentiableAt_id,fun v => ?_⟩
    simp [spinMap]
  | succ k ih =>
    dsimp only at ih ⊢
    let t := incident s u
    have a : Glass.change s z = z := (Glass.transport s (endY u) false).1
    have b : Glass.change t z = z := by
      rw [show z = _ from (incident_endpoint s u).symm]
      exact (Glass.transport t _ false).1
    have r : ‖z‖ < 1 := end_in s u
    have da := change_diff s r
    have db : DifferentiableAt ℝ (Glass.change t) (Glass.change s z) := a.symm ▸ change_diff t r
    have ab := db.comp z da
    have eq : (Glass.change t ∘ Glass.change s) z = z := by rw [Function.comp_apply,a,b]
    have d : DifferentiableAt ℝ (spinMap s t k) ((Glass.change t ∘ Glass.change s) z) := by
      rw [eq]
      exact ih.2.1
    rw [spinMap]
    refine ⟨?_,d.comp z ab,fun v => ?_⟩
    · rw [Function.comp_apply,eq]
      exact ih.1
    · rw [fderiv_comp z d ab,ContinuousLinearMap.comp_apply,eq,ih.2.2,
        fderiv_comp z db da,ContinuousLinearMap.comp_apply,a]
      have w (x : ℂ) : fderiv ℝ (Glass.change t) z x =
          unitDir t false (endY (incidentEnd s u)) ^ 2 * conj x := by
        rw [show z = _ from (incident_endpoint s u).symm]
        exact change_derivative _ _ _
      rw [w,change_derivative,relativeTangent,map_mul,map_pow,starRingEnd_self_apply,
        Nat.mul_succ,pow_add]
      unfold t
      ring

theorem spin_axis (s : Wall) (u : Bool) :
    let y := endY u
    let F := spinMap s (incident s u) (vertexOrder s u / 2)
    F (pt s y) = pt s y ∧ DifferentiableAt ℝ F (pt s y) ∧
    fderiv ℝ F (pt s y) (unitDir (outgoing s u) false y) = -unitDir s false y := by
  obtain ⟨e,d,k⟩ := spin_differential s u (vertexOrder s u / 2)
  refine ⟨e,d,?_⟩
  rw [k,outgoing]
  split
  · rename_i h
    rw [show 2 * (vertexOrder s u / 2) = vertexOrder s u by omega,relative_power,neg_one_mul]
  · rename_i h
    have p : incidentEnd s u = u := by
      rw [incidentEnd,if_neg (show vertexOrder s u ≠ 2 by omega)]
    have q : unitDir (incident s u) false (endY u) =
        relativeTangent s u * unitDir s false (endY u) := by
      rw [relativeTangent,p,mul_assoc,mul_comm (conj _),tangent_prod,mul_one]
    rw [q,← mul_assoc,← pow_succ,
      show 2 * (vertexOrder s u / 2) + 1 = vertexOrder s u by omega,relative_power,neg_one_mul]

#print axioms spin_axis

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

