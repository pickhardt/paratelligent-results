import WHilbert
import WNormal
import WRadialDiv

/-! # Multiplication by the radial field and its contractions

Each weight is continuous on the compact cut or the compact union of
paired sides. The multiplication operator is defined on L² classes
and its representatives agree with pointwise multiplication almost
everywhere. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

section
variable {T : Type} [MeasurableSpace T] [TopologicalSpace T] [OpensMeasurableSpace T]
  [CompactSpace T] (m : Measure T) {w : T → ℝ} (h : Continuous w)

omit [MeasurableSpace T] [OpensMeasurableSpace T] in
private theorem weightBound {w : T → ℝ} (h : Continuous w) : ∃ C : ℝ, ∀ t, ‖w t‖ ≤ C := by
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨C,fun t => b t (Set.mem_univ _)⟩

include h in
private theorem weightMem (f : RealL2 m) : MemLp (fun t => w t * f t) 2 m := by
  obtain ⟨C,b⟩ := weightBound h
  apply (Lp.memLp f).of_le_mul (c:=C) (h.aestronglyMeasurable.mul (Lp.memLp f).1)
  filter_upwards with t
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_right (b t) (norm_nonneg _)

private def weightMap : RealL2 m →ₗ[ℝ] RealL2 m where
  toFun f := (weightMem m h f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(weightMem m h (f+g)).coeFn_toLp,(weightMem m h f).coeFn_toLp,
      (weightMem m h g).coeFn_toLp,Lp.coeFn_add f g,
      Lp.coeFn_add ((weightMem m h f).toLp _) ((weightMem m h g).toLp _)] with t lhs a b i rhs
    rw [lhs,rhs,Pi.add_apply,a,b,i,Pi.add_apply,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(weightMem m h (c • f)).coeFn_toLp,(weightMem m h f).coeFn_toLp,
      Lp.coeFn_smul c f,Lp.coeFn_smul c ((weightMem m h f).toLp _)] with t lhs a i rhs
    rw [lhs]
    change _ = (c • ((weightMem m h f).toLp _)) t
    rw [rhs,Pi.smul_apply,a,i,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

private def multiplier : RealL2 m →L[ℝ] RealL2 m :=
  (weightMap m h).mkContinuous (weightBound h).choose (by
    intro f
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(weightMem m h f).coeFn_toLp] with t e
    change ‖((weightMem m h f).toLp _) t‖ ≤ _
    rw [e,norm_mul]
    exact mul_le_mul_of_nonneg_right ((weightBound h).choose_spec t) (norm_nonneg _))

private theorem multiplier_ae (f : RealL2 m) : ∀ᵐ p ∂m, multiplier m h f p = w p * f p :=
  (weightMem m h f).coeFn_toLp

end

theorem div_cont : Continuous (fun p : Faces => 2*cosh (pole.r p)) :=
  continuous_const.mul (continuous_cosh.comp pole_continuous)

theorem edge_cont : Continuous (fun p : Sides => sinh (pole.d p)) := by
  apply continuous_prod_of_discrete_left.mpr
  intro e
  exact continuous_const (y:=sinh (arsinh (Radial.weight e.1)))

/-- The two components are derivatives in the fixed orthonormal frame. -/
def force (i : Bool) (p : Faces) := rgradient Radial.potential p.2.val i

def contraction (p : Faces) := rhessianAt Radial.potential p.2.val false false +
  rhessianAt Radial.potential p.2.val true true

def normalWeight (p : Sides) :=
  let s := segments.wall p
  let y := segments.y p
  Radial.X (Atlas.pt s y) * (Radial.outward s y).re +
  Radial.Y (Atlas.pt s y) * (Radial.outward s y).im

theorem force_x (p : Faces) : force false p = Radial.X p.2.val :=
  Radial.gradient_eq p.2.property.1 false

theorem force_y (p : Faces) : force true p = Radial.Y p.2.val :=
  Radial.gradient_eq p.2.property.1 true

theorem contraction_eq (p : Faces) : contraction p = 2*cosh (pole.r p) :=
  Radial.divergence p

theorem normalWeight_eq (p : Sides) : normalWeight p = sinh (pole.d p) :=
  Radial.normal_on_sides p

theorem force_x_cont : Continuous (force false) := by
  rw [funext force_x]
  exact Radial.X_cont
theorem force_y_cont : Continuous (force true) := by
  rw [funext force_y]
  exact Radial.Y_cont
theorem contraction_cont : Continuous contraction := by
  rw [funext contraction_eq]
  exact div_cont
theorem normalWeight_cont : Continuous normalWeight := by
  rw [funext normalWeight_eq]
  exact edge_cont

def Xmul : RealL2 μ →L[ℝ] RealL2 μ := multiplier μ force_x_cont
def Ymul : RealL2 μ →L[ℝ] RealL2 μ := multiplier μ force_y_cont
def Cmul : RealL2 μ →L[ℝ] RealL2 μ := multiplier μ contraction_cont
def Dmul : RealL2 ν →L[ℝ] RealL2 ν := multiplier ν normalWeight_cont

theorem xmul_ae (f : RealL2 μ) : ∀ᵐ p ∂μ, Xmul f p = Radial.X p.2.val * f p := by
  filter_upwards [multiplier_ae μ force_x_cont f] with p e
  exact e.trans (congrArg (· * f p) (force_x p))

theorem ymul_ae (f : RealL2 μ) : ∀ᵐ p ∂μ, Ymul f p = Radial.Y p.2.val * f p := by
  filter_upwards [multiplier_ae μ force_y_cont f] with p e
  exact e.trans (congrArg (· * f p) (force_y p))

theorem cmul_ae (f : RealL2 μ) : ∀ᵐ p ∂μ, Cmul f p = 2*cosh (pole.r p) * f p := by
  filter_upwards [multiplier_ae μ contraction_cont f] with p e
  exact e.trans (congrArg (· * f p) (contraction_eq p))

theorem dmul_ae (f : RealL2 ν) : ∀ᵐ p ∂ν, Dmul f p = sinh (pole.d p) * f p := by
  filter_upwards [multiplier_ae ν normalWeight_cont f] with p e
  exact e.trans (congrArg (· * f p) (normalWeight_eq p))

#print axioms xmul_ae
#print axioms ymul_ae
#print axioms cmul_ae
#print axioms dmul_ae
end
end Klein.Stability.Tiles.Triangulation.Standard
