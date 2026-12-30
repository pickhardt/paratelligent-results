import WOut
import WPair
import WCoreSmooth

/-! # Boundary testing for an individual Hessian entry

The two traces of the gradient are components in an orthonormal
frame. Resolving the Cartesian test in this frame writes its flux
as a continuous linear functional on the whole product of jet spaces. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas Klein.Column
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

def probe (u f : RealField) (i j : Bool) : VF :=
  fun n k z => if k = j then u n z * rgradient (f n) z i else 0

private theorem line {f : ℂ → ℝ} {z : ℂ} (d : DifferentiableAt ℝ f z) (w : ℂ) :
    _root_.deriv (fun t => f (along z w t)) 0 = fderiv ℝ f z w :=
  (d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine z w) (by simp)).deriv

private theorem along_grad {f : ℂ → ℝ} {z : ℂ} (d : DifferentiableAt ℝ f z) (w : ℂ) :
    factor z * _root_.deriv (fun t => f (along z w t)) 0 =
      rgradient f z false * w.re + rgradient f z true * w.im := by
  have cf : rpartialLine false f z = fderiv ℝ f z 1 := line d 1
  have ci : rpartialLine true f z = fderiv ℝ f z Complex.I := line d Complex.I
  have eqw : w = w.re • (1:ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [line d,rgradient,rgradient,cf,ci]
  conv_lhs => rw [eqw,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

private theorem resolve_gradient {f : ℂ → ℝ} (d : ContDiff ℝ 2 f)
    (s : Wall) (y : ℝ) (i : Bool) :
    rgradient f (pt s y) i =
      Radial.coord i (Radial.outward s y) * rtraceAt f s true y +
      Radial.coord i (-Complex.I * dir s y) * tangential f s y := by
  have r : ‖dir s y‖ = 1 := by
    have q := Radial.unit_normal s y
    unfold Radial.outward at q
    split at q <;> simpa using q
  have p : (dir s y).re ^ 2 + (dir s y).im ^ 2 = 1 := by
    rw [← Radial.norm_identity,r,one_pow]
  have df := d.differentiable (by norm_num) (pt s y)
  have n : rtraceAt f s true y =
      rgradient f (pt s y) false * (Radial.outward s y).re +
      rgradient f (pt s y) true * (Radial.outward s y).im := by
    simp only [rtraceAt,if_true,Atlas.scale,Radial.outward]
    split
    · exact along_grad df _
    · rw [neg_mul,along_grad df,Complex.neg_re,Complex.neg_im]
      ring
  rw [n,tangential,along_grad df]
  have a := congrArg (fun t : ℝ => rgradient f (pt s y) i * t) p
  cases i <;> by_cases e : s = 0 <;>
    simp only [Radial.coord,Radial.outward,if_true,Bool.false_eq_true,if_false,
      e,ite_true,neg_mul,Complex.neg_re,Complex.neg_im,Complex.I_mul_re,
      Complex.I_mul_im,neg_neg] at * <;> linear_combination -a

private def testWeight (u : RealField) (i j b t : Bool) (p : Sides) : ℝ :=
  let s := segments.wall p
  let y := segments.y p
  let c := if t then Radial.coord i (-Complex.I * dir s y)
           else reverse b (Radial.coord i (Radial.outward s y))
  u (bankFace p b) (pt s y) * Radial.coord j (Radial.outward s y) * c

private theorem weight_mem (u : RealField) (hu : ∀ n, ContDiff ℝ 2 (u n)) (i j b t : Bool) :
    MemLp (testWeight u i j b t) 2 ν := by
  suffices c : Continuous (testWeight u i j b t) from
    c.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply continuous_prod_of_discrete_left.mpr
  intro e
  have cp (s : Wall) : Continuous (pt s) := by
    unfold pt
    fin_cases s <;> simp [Slice.mirror,Slice.straight,Slice.line,Slice.center,Slice.circular,
      Slice.arc,Slice.spiral] <;> fun_prop
  have cd (s : Wall) : Continuous (dir s) := by
    unfold dir
    fin_cases s <;> simp [Slice.mirror,Slice.straight,Slice.line,Slice.center,Slice.circular,
      Slice.arc,Slice.spiral] <;> fun_prop
  have cn : Continuous (Radial.outward e.1) := by
    unfold Radial.outward
    split_ifs
    · exact cd _
    · exact (cd _).neg
  have cc (a : Bool) : Continuous (Radial.coord a) := by
    cases a
    · exact Complex.continuous_re
    · exact Complex.continuous_im
  have q : Continuous (fun y : ℝ =>
      if t then Radial.coord i (-Complex.I * dir e.1 y)
      else reverse b (Radial.coord i (Radial.outward e.1 y))) := by
    split_ifs
    · exact (cc i).comp (continuous_const.mul (cd _))
    · unfold reverse
      split_ifs
      · exact ((cc i).comp cn).neg
      · exact (cc i).comp cn
  have h := (hu (if b then reflect false e.1 e.2.val else e.2.val)).continuous.comp (cp e.1)
  exact ((h.mul ((cc j).comp cn)).mul q).comp continuous_subtype_val

private theorem probe_value (u f : RealField) (hf : ∀ n, ContDiff ℝ 2 (f n))
    (i j b : Bool) (p : Sides) :
    flow (probe u f i j) p b =
      testWeight u i j b false p *
        reverse b (rtraceAt (f (bankFace p b)) (segments.wall p) true (segments.y p)) +
      testWeight u i j b true p *
        tangential (f (bankFace p b)) (segments.wall p) (segments.y p) := by
  have e : flow (probe u f i j) p b =
      u (bankFace p b) (pt (segments.wall p) (segments.y p)) *
      rgradient (f (bankFace p b)) (pt (segments.wall p) (segments.y p)) i *
      Radial.coord j (Radial.outward (segments.wall p) (segments.y p)) := by
    cases j <;> simp [flow,normalAt,probe,Radial.coord]
  rw [e,resolve_gradient (hf _)]
  cases b <;> simp only [testWeight,reverse,Bool.false_eq_true,if_false,if_true] <;> ring

private theorem test_bank {f : RealField} {w : Raw} (h : HasJet f w) (b : Bool) :
    ∀ᵐ p ∂ν, bank b true w p =
      reverse b (rtraceAt (f (bankFace p b)) (segments.wall p) true (segments.y p)) := by
  cases b
  · exact h.left true
  · exact h.right true

private theorem one_test (u : RealField) (hu : ∀ n, ContDiff ℝ 2 (u n)) (i j b : Bool) :
    ∃ L : Raw →L[ℝ] ℝ, (∀ w, bank b true w = 0 → tanL b w = 0 → L w = 0) ∧
      ∀ (f : RealField) (_ : ∀ n, ContDiff ℝ 2 (f n)) (w : Raw), HasJet f w →
        normData ν (fun p => flow (probe u f i j) p b) (L w) := by
  let n := (weight_mem u hu i j b false).toLp _
  let t := (weight_mem u hu i j b true).toLp _
  let L : Raw →L[ℝ] ℝ := (innerSL ℝ n).comp (bank b true) + (innerSL ℝ t).comp (tanL b)
  refine ⟨L,?_,?_⟩
  · intro w hn ht
    change ⟪n,bank b true w⟫ + ⟪t,tanL b w⟫ = 0
    rw [hn,ht,inner_zero_right,inner_zero_right,zero_add]
  · intro f hf w h
    have a := plus (pair n (bank b true w)) (pair t (tanL b w))
    have en : ∀ᵐ p ∂ν, n p = testWeight u i j b false p := (weight_mem u hu i j b false).coeFn_toLp
    have et : ∀ᵐ p ∂ν, t p = testWeight u i j b true p := (weight_mem u hu i j b true).coeFn_toLp
    have ht : ∀ᵐ p ∂ν, tanL b w p =
        tangential (f (bankFace p b)) (segments.wall p) (segments.y p) := h.tangent b
    have e : (fun p => n p * bank b true w p + t p * tanL b w p) =ᵐ[ν]
        fun p => flow (probe u f i j) p b := by
      filter_upwards [en,et,test_bank h b,ht] with p g k hn hs
      rw [g,k,hn,hs,probe_value u f hf]
    exact ⟨a.1.congr e,(integral_congr_ae e.symm).trans a.2⟩

theorem side_test (u : RealField) (hu : ∀ n, ContDiff ℝ 2 (u n)) (i j : Bool) :
    ∃ L : Raw →L[ℝ] ℝ,
      (∀ w, (∀ b, bank b true w = 0) → (∀ b, tanL b w = 0) → L w = 0) ∧
      ∀ (f : RealField) (_ : ∀ n, ContDiff ℝ 2 (f n)) (w : Raw), HasJet f w →
        (∫ p, flow (probe u f i j) p false + flow (probe u f i j) p true ∂ν) = L w := by
  obtain ⟨L,e,h⟩ := one_test u hu i j false
  obtain ⟨R,d,k⟩ := one_test u hu i j true
  refine ⟨L+R,?_,?_⟩
  · intro w n t
    rw [ContinuousLinearMap.add_apply,e w (n false) (t false),d w (n true) (t true),zero_add]
  · intro f hf w hw
    exact (plus (h f hf w hw) (k f hf w hw)).2

#print axioms side_test
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
