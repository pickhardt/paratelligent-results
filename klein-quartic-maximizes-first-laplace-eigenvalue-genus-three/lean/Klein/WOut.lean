import WGauss

/-! # Boundary fluxes on the two banks of a side

For the Green field we change the sign on the second bank to recover
the outward derivative there. For the two radial fields, only the square
of a normal derivative occurs. The normal and tangential components
then recover the squared norm of the gradient by orthonormality. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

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

private theorem green_normal {f : ℂ → ℝ} (d : ContDiff ℝ 2 f)
    (u : ℂ → ℝ) (s : Wall) (y : ℝ) :
    normalAt (greenField f u) s y = rtraceAt f s true y * rtraceAt u s false y := by
  have l := along_grad (d.differentiable (by norm_num) (pt s y)) (dir s y)
  have n : rtraceAt f s true y =
      rgradient f (pt s y) false * (Radial.outward s y).re +
      rgradient f (pt s y) true * (Radial.outward s y).im := by
    simp only [rtraceAt, if_true, Atlas.scale,Radial.outward]
    split
    · exact l
    · rw [neg_mul,l,Complex.neg_re,Complex.neg_im]
      ring
  rw [normalAt,n]
  simp only [greenField,rtraceAt,Bool.false_eq_true,if_false]
  ring

private theorem grad_sq {f : ℂ → ℝ} (d : ContDiff ℝ 2 f) (s : Wall) (y : ℝ) :
    vSq f (pt s y) = rtraceAt f s true y ^ 2 + tangential f s y ^ 2 := by
  have r : ‖dir s y‖ = 1 := by
    have q := Radial.unit_normal s y
    unfold Radial.outward at q
    split at q <;> simpa using q
  have p : (dir s y).re ^ 2 + (dir s y).im ^ 2 = 1 := by
    rw [← Radial.norm_identity,r,one_pow]
  have df := d.differentiable (by norm_num) (pt s y)
  have t : rtraceAt f s true y ^ 2 =
      (rgradient f (pt s y) false * (dir s y).re +
      rgradient f (pt s y) true * (dir s y).im)^2 := by
    simp only [rtraceAt,if_true,Atlas.scale]
    split <;> simp only [neg_mul,along_grad df,neg_sq]
  rw [t,tangential,along_grad df]
  simp only [neg_mul, Complex.neg_re,Complex.neg_im,Complex.I_mul_re,Complex.I_mul_im,neg_neg]
  unfold vSq
  linear_combination -(rgradient f (pt s y) false ^ 2 + rgradient f (pt s y) true ^ 2) * p

private theorem radial_flow (u : RealField) (p : Sides) (b : Bool) :
    flow (fun i => radialField (u i)) p b =
      Real.sinh (pole.d p) * u (bankFace p b) (pt (segments.wall p) (segments.y p)) := by
  have n := Radial.normal_on_sides p
  dsimp only at n
  rw [← n]
  simp only [flow,normalAt,radialField,Radial.field_x,Radial.field_y]
  ring

variable {f u : RealField} {z w : Raw}

private theorem leftBank (e : HasJet f z) (b : Bool) :
    ∀ᵐ p ∂ν, bank false b z p =
      rtraceAt (f (bankFace p false)) (segments.wall p) b (segments.y p) := e.left b

private theorem rightBank (e : HasJet f z) (b : Bool) :
    ∀ᵐ p ∂ν, bank true b z p =
      reverse b (rtraceAt (f (bankFace p true)) (segments.wall p) b (segments.y p)) :=
  e.right b

private theorem tangentBank (e : HasJet f z) (b : Bool) :
    ∀ᵐ p ∂ν, tanL b z p =
      tangential (f (bankFace p b)) (segments.wall p) (segments.y p) := e.tangent b

theorem green_flow (hf : ∀ i, ContDiff ℝ 2 (f i)) (_hu : ∀ i, ContDiff ℝ 2 (u i))
    (h : HasJet f z) (k : HasJet u w) :
    ∀ᵐ p ∂ν, flow (fun i => greenField (f i) (u i)) p false +
      flow (fun i => greenField (f i) (u i)) p true =
      bank false true z p * bank false false w p - bank true true z p * bank true false w p := by
  filter_upwards [leftBank h true,rightBank h true,leftBank k false,rightBank k false]
    with p hl hr kl kr
  rw [flow,flow,green_normal (hf _),green_normal (hf _),hl,hr,kl,kr]
  simp only [reverse,if_true,Bool.false_eq_true,if_false]
  ring

theorem field_flow (_hf : ∀ i, ContDiff ℝ 2 (f i)) (h : HasJet f z) :
    ∀ᵐ p ∂ν, flow (fun i => radialField (fun x => (f i x)^2)) p false +
      flow (fun i => radialField (fun x => (f i x)^2)) p true =
      bank false false z p * Dmul (bank false false z) p +
      bank true false z p * Dmul (bank true false z) p := by
  filter_upwards [leftBank h false,rightBank h false,dmul_ae (bank false false z),
    dmul_ae (bank true false z)] with p hl hr dl dr
  rw [radial_flow (fun i x => (f i x)^2),radial_flow (fun i x => (f i x)^2),dl,dr,hl,hr]
  simp only [reverse,rtraceAt,Bool.false_eq_true,if_false]
  ring

theorem grad_flow (hf : ∀ i, ContDiff ℝ 2 (f i)) (h : HasJet f z) :
    ∀ᵐ p ∂ν, flow (fun i => radialField (vSq (f i))) p false +
      flow (fun i => radialField (vSq (f i))) p true =
      (bank false true z p * Dmul (bank false true z) p +
       bank true true z p * Dmul (bank true true z) p) +
      (tanL false z p * Dmul (tanL false z) p + tanL true z p * Dmul (tanL true z) p) := by
  filter_upwards [leftBank h true,rightBank h true,tangentBank h false,tangentBank h true,
    dmul_ae (bank false true z),dmul_ae (bank true true z),dmul_ae (tanL false z),
    dmul_ae (tanL true z)] with p hl hr tl tr dl dr el er
  rw [radial_flow (fun i => vSq (f i)),radial_flow (fun i => vSq (f i)),
    grad_sq (hf _),grad_sq (hf _),dl,dr,el,er,hl,hr,tl,tr]
  simp only [reverse,if_true]
  ring

#print axioms green_flow
#print axioms field_flow
#print axioms grad_flow
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
