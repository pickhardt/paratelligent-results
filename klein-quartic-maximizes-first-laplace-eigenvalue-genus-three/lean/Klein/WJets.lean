import WComponents

/-! Real coordinates on the complex trial column commute with covariant
differentiation and with the two trace operations on paired sides. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

def rpartialLine (i : Bool) (f : ℂ → ℝ) (z : ℂ) :=
  _root_.deriv (fun t => f (Jet.along z i t)) 0

def rgradient (f : ℂ → ℝ) (z : ℂ) (i : Bool) :=
  factor z * rpartialLine i f z

def rhessianAt (f : ℂ → ℝ) (z : ℂ) (i j : Bool) :=
  (factor z)^2 * (rpartialLine j (rpartialLine i f) z -
    symbol z i j false * rpartialLine false f z -
    symbol z i j true * rpartialLine true f z)

def rtraceAt (f : ℂ → ℝ) (s : Wall) (b : Bool) (y : ℝ) :=
  if b then Atlas.scale s y * _root_.deriv (fun t => f (along (pt s y) (dir s y) t)) 0
  else f (pt s y)

theorem take_line (j : Fin 16) {f : ℂ → Vec} {z : ℂ} (d : DifferentiableAt ℝ f z) (w : ℂ) :
    takeCoord j (_root_.deriv (fun t : ℝ => f (z + t • w)) 0) =
      _root_.deriv (fun t : ℝ => takeCoord j (f (z + t • w))) 0 := by
  have h := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (Jet.affine z w) (by simp)
  have l : _root_.deriv (fun t : ℝ => f (z + t • w)) 0 = fderiv ℝ f z w := h.deriv
  rw [l]
  exact ((takeCoord j).hasFDerivAt.comp_hasDerivAt 0 h).deriv.symm

theorem take_first (j : Fin 16) {f : ℂ → Vec} {z : ℂ} (d : DifferentiableAt ℝ f z) (i : Bool) :
    takeCoord j (partialLine i f z) = rpartialLine i (takeCoord j ∘ f) z :=
  take_line j d (Jet.direction i)

theorem take_gradient_at (j : Fin 16) {f : ℂ → Vec} {z : ℂ} (d : DifferentiableAt ℝ f z)
    (b : Bool) : takeCoord j (gradient f z b) = rgradient (takeCoord j ∘ f) z b := by
  rw [gradient,rgradient,Complex.coe_smul,map_smul,smul_eq_mul,take_first _ d]

theorem take_gradient (j : Fin 16) {f : ℂ → Vec} (d : ContDiff ℝ 2 f) (z : ℂ) (b : Bool) :
    takeCoord j (gradient f z b) = rgradient (takeCoord j ∘ f) z b :=
  take_gradient_at j (d.differentiable (by norm_num) z) b

theorem partial_diff {f : ℂ → Vec} (d : ContDiff ℝ 2 f) (i : Bool) :
    Differentiable ℝ (partialLine i f) := by
  have e : partialLine i f = fun z => fderiv ℝ f z (Jet.direction i) := by
    funext z
    exact ((d.differentiable (by norm_num) z).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (Jet.affine z (Jet.direction i)) (by simp)).deriv
  rw [e]
  have h : ContDiff ℝ 1 (fderiv ℝ f) := d.fderiv_right (by norm_num)
  exact (h.differentiable le_rfl).clm_apply (differentiable_const _)

theorem take_hessian (j : Fin 16) {f : ℂ → Vec} (d : ContDiff ℝ 2 f)
    (z : ℂ) (i k : Bool) :
    takeCoord j (hessianAt f z i k) = rhessianAt (takeCoord j ∘ f) z i k := by
  have d' := d.differentiable (by norm_num)
  have a : takeCoord j ∘ partialLine i f = rpartialLine i (takeCoord j ∘ f) :=
    funext fun x => take_first j (d' x) i
  rw [hessianAt,rhessianAt,←Complex.ofReal_pow]
  simp only [Complex.coe_smul,map_smul,map_sub,smul_eq_mul,take_first _ (d' z),
    take_first _ (partial_diff d i z),a]

theorem take_trace (j : Fin 16) {f : ℂ → Vec} (d : ContDiff ℝ 2 f)
    (s : Wall) (b : Bool) (y : ℝ) :
    takeCoord j (traceAt f s b y) = rtraceAt (takeCoord j ∘ f) s b y := by
  cases b
  · rfl
  · simp only [traceAt,rtraceAt,if_true,Complex.coe_smul,map_smul,smul_eq_mul]
    exact congrArg (Atlas.scale s y * ·) (take_line j (d.differentiable (by norm_num)
      (pt s y)) (dir s y))

theorem assemble_contDiffOn {f : Fin 16 → ℂ → ℝ} {s : Set ℂ}
    (h : ∀ j, ContDiffOn ℝ 1 (f j) s) :
    ContDiffOn ℝ 1 (fun z => assemble (fun j => f j z)) s := by
  have d : ContDiffOn ℝ 1 (fun z j => f j z) s := contDiffOn_pi.mpr h
  exact assemble.contDiff.comp_contDiffOn d

#print axioms take_gradient
#print axioms take_hessian
#print axioms take_trace
#print axioms assemble_contDiffOn
end
end Klein.Stability.Tiles.Triangulation.Standard
