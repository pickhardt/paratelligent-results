import XLength
import XCommon
import WNormal

/-! # Pointwise energy in the tangent and normal directions
The chart contains a unitary matrix on the target and an orthonormal
change of frame on the source. Neither changes the sum of the two
squared directional derivatives. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Klein.Column

private theorem quarter (s : Wall) (y : ℝ) :
    unitDir s true y = Complex.I * unitDir s false y := by
  fin_cases s <;> simp [unitDir,Slice.mirror,Slice.straight,Slice.circular,Slice.line,Slice.arc,
    Slice.rotate,← mul_assoc]

private theorem tangent_unit (s : Wall) (y : ℝ) : ‖unitDir s false y‖ = 1 := by
  have h : ‖unitDir s true y‖ = 1 := by
    change ‖dir s y‖ = 1
    have p := Radial.unit_normal s y
    unfold Radial.outward at p
    split at p <;> simpa using p
  rwa [quarter,norm_mul,Complex.norm_I,one_mul] at h

private theorem frame_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℂ →L[ℝ] E) (v : ℂ) (h : ‖v‖ = 1) :
    ‖L v‖^2 + ‖L (Complex.I * v)‖^2 = ‖L 1‖^2 + ‖L Complex.I‖^2 := by
  have a : L v = v.re • L 1 + v.im • L Complex.I := by
    rw [← map_smul,← map_smul,← map_add]
    congr 1
    apply Complex.ext <;> simp [Complex.real_smul]
  have b : L (Complex.I * v) = v.re • L Complex.I - v.im • L 1 := by
    rw [← map_smul,← map_smul,← map_sub]
    congr 1
    apply Complex.ext <;> simp [Complex.real_smul]
  have t : v.re^2 + v.im^2 = 1 := by rw [← Radial.norm_identity,h,one_pow]
  rw [a,b,norm_add_sq_real,norm_sub_sq_real]
  simp only [real_inner_smul_left,real_inner_smul_right,real_inner_comm (L Complex.I) (L 1),
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linear_combination (‖L 1‖^2 + ‖L Complex.I‖^2)*t

private theorem line_eq (a : Face) (z d : ℂ) :
    HasDerivAt (trialField a ∘ along z d) (fderiv ℝ (trialField a) z d) 0 := by
  have t := (trialSmooth a).differentiable (by norm_num) z
  exact t.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine z d) (by simp [Atlas.along])

private theorem axis_norm (a : Face) (z : ℂ) (n : Bool) :
    ‖fderiv ℝ (trialField a) z (Jet.direction n)‖ = ‖partialD z n‖ := by
  have h : fderiv ℝ (trialField a) z (Jet.direction n) =
      partialLine n (trialField a) z := (line_eq a z _).deriv.symm
  rw [h,firstLine,true_first,LinearIsometryEquiv.norm_map]

private theorem chart_sq (b : Fin 36) (n : Bool) (y : ℝ) :
    (∑ i : Fin 8, ‖(Glass.gauge b y : ℂ) * chartRead trialField b n i y‖^2) =
      Glass.gauge b y ^ 2 *
        ‖fderiv ℝ (trialField (faceOf b)) (pt (Glass.wallAt b) y)
          (unitDir (Glass.wallAt b) n y)‖^2 := by
  have s : ‖Glass.sign b n‖ = 1 := by
    cases n <;> cases e : (tile b).2.sign <;> simp [Glass.sign,orient,e]
  rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (⟨i.val%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  let p := (PiLp.proj 2 (fun _ : Fin 8 => ℂ) (𝕜 := ℝ) i)
  let z := pt (Glass.wallAt b) y
  let d := unitDir (Glass.wallAt b) n y
  have w : _root_.deriv ((fun u => trialField (faceOf b) u i) ∘ along z d) 0 =
      fderiv ℝ (trialField (faceOf b)) z d i :=
    (p.hasFDerivAt.comp_hasDerivAt 0 (line_eq (faceOf b) z d)).deriv
  rw [chartRead,dif_pos b.isLt,e,w,norm_mul,norm_mul,s,one_mul,mul_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem chart_energy (b : Fin 36) (y : ℝ) :
    (∑ i : Fin 8, ‖(Glass.gauge b y : ℂ) * chartRead trialField b false i y‖^2) +
    (∑ i : Fin 8, ‖(Glass.gauge b y : ℂ) * chartRead trialField b true i y‖^2) =
      Tiles.gradient (pt (Glass.wallAt b) y) := by
  rw [chart_sq,chart_sq,← mul_add,quarter,frame_sq _ _ (tangent_unit _ _)]
  have eq (n : Bool) := axis_norm (faceOf b) (pt (Glass.wallAt b) y) n
  rw [show (1:ℂ) = Jet.direction false from rfl,show Complex.I = Jet.direction true from rfl,
    eq,eq]
  rfl

#print axioms chart_energy


end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

