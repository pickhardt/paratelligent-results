import JBModel
import JBCartesian
import JCReadout

/-! # Computing the four norm identities from a single section

The scalar Laplacian is the negative metric trace of the Hessian.
For a vector-valued section this applies in each target coordinate.
The Hilbert space stores all four kinds of L² data isometrically. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

def covariant (z : ℂ) (i j : Bool) : Vec :=
  ((factor z:ℂ)^2) • tensor z i j
def sizeSq (v : Bool → Bool → Vec) : ℝ :=
  (‖v false false‖^2 + ‖v false true‖^2) + (‖v true false‖^2 + ‖v true true‖^2)

theorem hess_size (z : ℂ) (T : Vec ≃ₗᵢ[ℂ] Vec) :
    sizeSq (fun i j => T (covariant z i j)) = hessian z := by
  simp only [sizeSq,covariant,LinearIsometryEquiv.norm_map,norm_smul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,hessian]
  ring

theorem contract (z : ℂ) :
    -covariant z false false - covariant z true true =
    -((factor z:ℂ)^2) • (partialDD z false false + partialDD z true true) := by
  simp [covariant,tensor,symbol,smul_add,smul_sub]
  abel

def physicalFirst (z : ℂ) (i : Bool) :=
  (factor z:ℂ) • partialLine i F z

def physicalSecond (z : ℂ) (i j : Bool) :=
  ((factor z:ℂ)^2) • (partialLine j (partialLine i F) z -
    (symbol z i j false:ℂ) • partialLine false F z -
    (symbol z i j true:ℂ) • partialLine true F z)

structure SectionData (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μ : Measure S) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : ℝ) where
  domain : Domain H μ ν
  spectrum : Expansion domain.calculus g
  point : S → KDensity.Point
  f : H
  classAction : Equivariant μ spectrum f (fun x => Tiles.chart (point x))
  boundaries : Edges ν domain.calculus f
  area : μ.real Set.univ = 8 * Real.pi
  lengths : Fin 504 → ℝ
  boundary : ν.real Set.univ = ∑ j, lengths j
  diameter : ∀ j, lengths j ≤ 1
  eval : ComplexTest.Evaluation μ domain.calculus
  value : ∀ᵐ x ∂μ, eval.val f x = classAction.transport x (F (diskCoord (point x)))
  alongX : ∀ᵐ x ∂μ, eval.dx f x =
    classAction.transport x (physicalFirst (diskCoord (point x)) false)
  alongY : ∀ᵐ x ∂μ, eval.dy f x =
    classAction.transport x (physicalFirst (diskCoord (point x)) true)
  hess : H →ₗ[ℝ] S → Bool → Bool → Vec
  second : ∀ z, Integrable (fun x => sizeSq (hess z x)) μ ∧
    (∫ x, sizeSq (hess z x) ∂μ) = ‖domain.dd z‖^2
  connection : ∀ᵐ x ∂μ, ∀ i j, hess f x i j =
    classAction.transport x (physicalSecond (diskCoord (point x)) i j)
  repr : H →ₗ[ℝ] S → Vec
  isometry : ∀ z, Integrable (fun x => ‖repr z x‖^2) μ ∧
    (∫ x, ‖repr z x‖^2 ∂μ) = ‖z‖^2
  inclusion : ∀ z, ∀ᵐ x ∂μ, repr (domain.u z) x = eval.val z x
  laplace : ∀ z, ∀ᵐ x ∂μ, repr (domain.lap z) x = -hess z x false false - hess z x true true

namespace SectionData
variable (a : SectionData H μ ν g)

theorem horizontal : ∀ᵐ x ∂μ, a.eval.dx a.f x =
    a.classAction.transport x (Tiles.deriv (diskCoord (a.point x)) false) := by
  simpa only [physicalFirst,true_first,Tiles.deriv] using a.alongX

theorem vertical : ∀ᵐ x ∂μ, a.eval.dy a.f x =
    a.classAction.transport x (Tiles.deriv (diskCoord (a.point x)) true) := by
  simpa only [physicalFirst,true_first,Tiles.deriv] using a.alongY

theorem hessian : ∀ᵐ x ∂μ, ∀ i j, a.hess a.f x i j =
    a.classAction.transport x (covariant (diskCoord (a.point x)) i j) := by
  have h := a.connection
  simp only [physicalSecond,true_second] at h
  simpa only [true_first,covariant,tensor] using h

omit [IsFiniteMeasure μ] in
theorem integral_transport {v w : S → ℝ} {t : ℝ} (h : Integrable v μ ∧ (∫ x, v x ∂μ) = t)
    (e : v =ᵐ[μ] w) : Integrable w μ ∧ t = ∫ x, w x ∂μ :=
  ⟨h.1.congr e,h.2.symm.trans (integral_congr_ae e)⟩

theorem volume : Integrable (fun x => ‖F (diskCoord (a.point x))‖^2) μ ∧
    ‖a.domain.u a.f‖^2 = ∫ x, ‖F (diskCoord (a.point x))‖^2 ∂μ := by
  apply integral_transport (a.eval.volume a.f)
  filter_upwards [a.value] with x e
  simp only [e,LinearIsometryEquiv.norm_map]

theorem first : Integrable (fun x => gradient (diskCoord (a.point x))) μ ∧
    ‖a.domain.d a.f‖^2 = ∫ x, gradient (diskCoord (a.point x)) ∂μ := by
  apply integral_transport (a.eval.energy a.f)
  filter_upwards [a.horizontal,a.vertical] with x e d
  simp only [e,d,LinearIsometryEquiv.norm_map,grad_eq]

theorem secondNorm : Integrable (fun x => Tiles.hessian (diskCoord (a.point x))) μ ∧
    ‖a.domain.dd a.f‖^2 = ∫ x, Tiles.hessian (diskCoord (a.point x)) ∂μ := by
  apply integral_transport (a.second a.f)
  filter_upwards [a.hessian] with x e
  exact (congrArg sizeSq (funext (fun i => funext (e i)))).trans (hess_size _ _)

theorem polynomial (z : ℂ) : -((factor z:ℂ)^2) • (partialDD z false false + partialDD z true true)
    - (Column.ell:ℂ) • F z = remainder z := by
  have h := laplace_eq z
  rw [diskLaplacian,true_second,true_second] at h
  exact h

theorem residual :
    Integrable (fun x => ‖remainder (diskCoord (a.point x))‖^2) μ ∧
    ‖a.domain.calculus.shifted a.f‖^2 = ∫ x, ‖remainder (diskCoord (a.point x))‖^2 ∂μ := by
  apply integral_transport (a.isometry (a.domain.calculus.shifted a.f))
  filter_upwards [a.value,a.hessian,a.inclusion a.f,a.laplace a.f] with x v h u d
  let z := diskCoord (a.point x)
  have e : a.repr (a.domain.calculus.shifted a.f) x = a.classAction.transport x (remainder z) := by
    change a.repr (a.domain.lap a.f - Column.ell • a.domain.u a.f) x = _
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,d,u,v,h,h,← Complex.coe_smul,
      ← map_neg,← map_sub,← map_smul,← map_sub,contract]
    exact congrArg _ (polynomial z)
  exact congrArg (fun r : ℝ => r^2) ((congrArg norm e).trans (LinearIsometryEquiv.norm_map _ _))

def data : ReferenceData H μ ν g where
  domain := a.domain
  spectrum := a.spectrum
  point := a.point
  f := a.f
  classAction := a.classAction
  boundaries := a.boundaries
  area := a.area
  lengths := a.lengths
  boundary := a.boundary
  diameter := a.diameter
  value := a.volume
  first := a.first
  second := a.secondNorm
  equation := a.residual

#print axioms data

end SectionData
end
end Klein.Stability.Tiles
